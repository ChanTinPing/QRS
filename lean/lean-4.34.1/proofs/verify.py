#!/usr/bin/env python3
"""Verify a pinned proof closure in a plain export or in its enclosing checkout at HEAD."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
LEAN_VERSION = "4.37.1"
LEAN_COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
EXTERNAL = {"Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop",
            "Qq", "Plausible", "Cli", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+"
    r"(?:all[ \t]+)?([A-Za-z0-9_'.]+)[ \t]*(?:--[^\n]*)?$", re.MULTILINE
)
DECLARATION = re.compile(r"[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*")
OBJECT = re.compile(r"(?:[0-9a-f]{40}|[0-9a-f]{64})")
AUDIT = """
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  let mut seen : NameSet := {}
  for (name, info) in env.constants do
    unless info.isTheorem do continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx]!
    unless (`Response).isPrefixOf mod || (#[EXTRA_MODULES] : Array Name).contains mod do continue
    modules := modules.insert mod
    count := count + 1
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} in {mod} depends on {ax}"
      seen := seen.insert ax
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Checked {count} theorem declarations in {modules.toArray.size} modules. Axioms {seen.toArray}."
"""

# The spin-glass release also checks definitions, local ownership and the
# declaration kind of every selected result before printing its type.
SPIN_REPLAY = ("proofs/SpinGlassReplay.lean", "008183a5a8dd3d2da042a927c12556642eed4845")
SPIN_AUDIT = r"""
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let wanted : Array Name := #[EXTRA_MODULES]
  let keep := wanted.foldl (fun (s : NameSet) n => s.insert n) {}
  let endpoints : Array Name := #[SPIN_ENDPOINTS]
  if wanted.isEmpty || endpoints.isEmpty then throwError "Empty audit plan"
  for mod in wanted do
    unless env.header.moduleNames.contains mod do
      throwError "Planned module {mod} was not imported"
  for name in endpoints do
    let some info := env.find? name | throwError "Unknown endpoint {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Unknown origin of {name}"
    let mod := env.header.moduleNames[idx]!
    unless keep.contains mod do
      throwError "Endpoint {name} belongs to unplanned module {mod}"
    unless info.isTheorem do
      throwError "Endpoint {name} in {mod} is not a theorem declaration"
  let mut rows : Array String := #[]
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut mods : NameSet := {}
  let mut theoremMods : NameSet := {}
  let mut seen : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx]!
    unless keep.contains mod do continue
    mods := mods.insert mod
    constants := constants + 1
    rows := rows.push ((if info.isTheorem then "T" else "C") ++ "\t" ++ toString name ++ "\n")
    if info.isUnsafe || info.isPartial || info.isAxiom then
      throwError "Unsafe, partial or axiomatic declaration {name} in {mod}"
    match info with
    | .opaqueInfo _ => throwError "Opaque declaration {name} in {mod}"
    | _ => pure ()
    if info.isTheorem then
      theorems := theorems + 1
      theoremMods := theoremMods.insert mod
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} in {mod} depends on {ax}"
      seen := seen.insert ax
  if theorems == 0 then throwError "No project theorems found"
  IO.FS.writeFile "AuditNames.tsv" (String.join rows.toList)
  logInfo m!"Checked {constants} constants from {mods.toArray.size} modules. Axioms {seen.toArray}."
  logInfo m!"Checked {theorems} theorems from {theoremMods.toArray.size} modules and {endpoints.size} named endpoints."
  logInfo m!"No declarations in {wanted.filter (fun m => !mods.contains m)}."
  logInfo m!"No theorems in {wanted.filter (fun m => !theoremMods.contains m)}."
"""


def git(path, *args):
    return subprocess.check_output(["git", "-C", path, *args])


def member_path(path):
    return re.fullmatch(r"[a-zA-Z0-9_./-]+", path) and all(
        part not in {"", ".", ".."} for part in path.split("/")
    )


def read_manifest(raw, label):
    result = {}
    for row in raw.decode("utf-8").splitlines():
        items = row.split("\t")
        if len(items) != 2 or not OBJECT.fullmatch(items[0]) or not member_path(items[1]):
            raise ValueError(f"{label}: invalid manifest row {row!r}")
        oid, path = items
        if path in result:
            raise ValueError(f"{label}: repeated path {path}")
        result[path] = oid
    return result


# Each lane fixes both of its own manifests, relative to the Lean project.
# A warning exception cannot be borrowed from another paper.
LANES = {
    "er": [
        "ERThreshold",
        [
            "Response.ERLower.WordKernel.er_threshold_location"
        ],
        [
            "IMPORT-OBJECTS.tsv",
            "9d6ba3e726e7e608334682162760a34acd98d961",
            911
        ],
        [
            "UPSTREAM-WARNING-OBJECTS.tsv",
            "1995ad8f23461702c3594d99ee7eedc8a52265b9",
            46
        ]
    ],
    "regular": [
        "DotRegularActualFinal",
        [
            "Response.Regular.DotOuter.regular_sides_actual",
            "Response.Regular.DotOuter.regular_chromatic_actual"
        ],
        [
            "IMPORT-OBJECTS.tsv",
            "73216d3bc0986b6fe12a8e816f4200de76978f5a",
            917
        ],
        [
            "UPSTREAM-WARNING-OBJECTS.tsv",
            "fe4892d5e8a1ce36c928c1d55b936f0f4f733714",
            29
        ]
    ],
    "spin-glass": [
        "SpinGlass",
        [
            "GaussianOrder.theorem_one",
            "BoundaryTail.nonmerging",
            "BorelTilt.signed_full",
            "BorelTilt.positive_full",
            "HEA.limits",
            "HEA.high_temperature",
            "FVOrder.theorem_four",
            "Disorder.finite_variance",
            "FVExterior.weak_uniqueness",
            "FVGibbs.gaussian",
            "FVGibbs.theorem_five",
            "FVGibbs.threshold",
            "FVGibbs.Metastate.threshold",
            "FVGibbs.Metastate.Sites.threshold",
            "PowerTilt.power_full",
            "LegacyCode.appendix",
            "PriorCode.appendix",
            "BorelTilt.pair_limit",
            "ChainBoundary.prob",
            "FVChaos.oscillation",
            "FVCompare.crossing",
            "FVCompare.crossing_of_shrink",
            "FVCompare.finite_second",
            "FVConditional.dilation",
            "FVConditional.rectangle",
            "FVConditional.release",
            "FVExterior.magnetization_large",
            "FVExterior.negative_limit",
            "FVFlexible.estimate",
            "FVFlexible.power",
            "FVFlexible.power_cap",
            "FVGibbs.DLR.integral",
            "FVGibbs.Gibbs.exterior",
            "FVGibbs.Metastate.Result.asymmetric",
            "FVGibbs.Metastate.Sites.all_sites",
            "FVGibbs.Metastate.Sites.pair_transfer",
            "FVGibbs.Metastate.Sites.statistics",
            "FVGibbs.Metastate.T_compose",
            "FVGibbs.Metastate.T_inverse",
            "FVGibbs.Metastate.T_plus_eventually",
            "FVGibbs.Metastate.T_reverse",
            "FVGibbs.Metastate.act",
            "FVGibbs.Metastate.conditional_gibbs",
            "FVGibbs.Metastate.conditional_reversal",
            "FVGibbs.Metastate.continuous_T",
            "FVGibbs.Metastate.covariance",
            "FVGibbs.Metastate.covariance_mass",
            "FVGibbs.Metastate.exchange_limit",
            "FVGibbs.Metastate.exchange_preserving",
            "FVGibbs.Metastate.gaussian_threshold",
            "FVGibbs.Metastate.integral_T",
            "FVGibbs.Metastate.integral_code",
            "FVGibbs.Metastate.joint_limit",
            "FVGibbs.Metastate.joint_reversal",
            "FVGibbs.Metastate.mass_lower",
            "FVGibbs.Metastate.maximal_tail",
            "FVGibbs.Metastate.on_witness",
            "FVGibbs.Metastate.properties",
            "FVGibbs.Metastate.support_cluster",
            "FVGibbs.conditional",
            "FVGibbs.finite_balance",
            "FVGibbs.gibbs_of_balance",
            "FVGibbs.limit_balance",
            "FVGibbs.on_exhaustion",
            "FVGibbs.oscillation_integrals",
            "FVGibbs.real_minus",
            "FVGibbs.reversal",
            "FVGibbs.reverse_gibbs",
            "FVGibbs.single_cylinders",
            "FVOrder.nonempty_values",
            "FVOrder.separation",
            "FVRank.covariance",
            "FVRank.finite_bias",
            "FVRank.lower",
            "FVRate.joint_independent",
            "FVRate.terminal_independent",
            "FVRateLoss.large",
            "FVRateLoss.rate",
            "FVRateLoss.rectangle",
            "FVTail.maximal",
            "FVTail.maximal_tail",
            "FVTerminal.Triangle.obstruction",
            "FVTerminal.Triangle.probability",
            "FVTerminal.Triangle.ties",
            "FVTerminal.atomless",
            "FVTerminal.concentration_bound",
            "FVTerminal.concentration_sqrt",
            "FVTerminal.edge_concentration",
            "FVTerminal.terminal",
            "FVTerminal.terminal_sq",
            "FiniteField.std_prob",
            "GaussianGap.all_lengths",
            "GaussianGap.magnetic_identity",
            "GaussianGap.negative",
            "GaussianGap.quantitative",
            "GaussianGap.uniform",
            "GaussianMeasure.probability",
            "GaussianOrder.nonempty_values",
            "GaussianPairLaw.centered_prob",
            "GaussianPairLaw.law_prob",
            "GaussianPairLaw.triple_prob",
            "HEA.reduction",
            "HEA.sum_expected",
            "HEA.telescope",
            "InfiniteExterior.all_exteriors_ae",
            "LegacyCode.Design.both",
            "LegacyCode.Design.energy_distance",
            "LegacyCode.Design.linear_energy",
            "LegacyCode.Design.linear_maximum",
            "LegacyCode.Design.obstruction",
            "LegacyCode.Design.path_count",
            "LegacyCode.Design.thermal_lower",
            "LocalField.positive",
            "Multiaffine.chain",
            "Multiaffine.nonzero",
            "OriginSection.fixed_site",
            "OriginalBounds.joint",
            "OriginalBounds.large",
            "OriginalBounds.rectangle",
            "PowerTilt.finite_power",
            "PowerTilt.power",
            "PowerTilt.soft_power",
            "PriorCode.obstruction",
            "QuantitativeChain.cross_independent",
            "QuantitativeChain.independent",
            "QuantitativeChain.majorant",
            "QuantitativeChain.summable",
            "QuantitativeChain.tensor_q",
            "QuantitativeChain.tensor_unit",
            "QuantitativeChainLoss.chain_loss",
            "QuantitativeChainLoss.internal",
            "QuantitativeChainLoss.lengths",
            "QuantitativeChainLoss.loss_pointwise",
            "QuantitativeChainLoss.lossbound_independent",
            "QuantitativeChainLoss.no_duplicates",
            "QuantitativeChainLoss.path_average",
            "QuantitativeChainLoss.stable",
            "QuantitativeChainLoss.sum_intervals",
            "QuantitativeChainLoss.telescope",
            "QuantitativeHEA.descendant_average",
            "QuantitativeHEA.faster_series",
            "QuantitativeHEA.geometric",
            "QuantitativeHEA.grouped_telescope",
            "QuantitativeHEA.high_temperature",
            "QuantitativeHEA.loss_bound",
            "QuantitativeHEA.series_bound",
            "QuantitativeHEA.variance",
            "QuantitativePairs.susceptibility_independent",
            "QuantitativeSigned.differential",
            "QuantitativeSigned.differentiate",
            "QuantitativeSigned.ibp",
            "QuantitativeSigned.negative_part",
            "QuantitativeSigned.residual_comparison",
            "QuantitativeSigned.shift",
            "QuantitativeSigned.signs",
            "QuantitativeSigned.translate",
            "QuantitativeSigned.weighted",
            "QuantitativeTilt.centered",
            "QuantitativeTilt.change_of_scale",
            "QuantitativeTilt.local_estimate",
            "QuantitativeTilt.rate",
            "QuantitativeTilt.soft_max",
            "QuantitativeTilt.threshold",
            "Scales.D_antitone",
            "Scales.D_tail",
            "Scales.series_tendsto",
            "SharpHot.chain",
            "SharpHot.chain_susceptibility",
            "SharpHot.conditional_zero",
            "SharpHot.edge_slope",
            "SharpHot.graph",
            "SharpHot.individual",
            "SharpHot.susceptibility",
            "SignedProof.signed",
            "SpinChain.expect_energy",
            "SpinChain.high_temperature",
            "SpinChain.low_temperature",
            "SpinChain.order",
            "SpinChain.order_all",
            "SpinChain.order_independent",
            "SpinChain.two_regimes",
            "Transitive.cycle",
            "Transitive.cycle_row",
            "Transitive.tree",
            "Transitive.tree_row",
            "Transitive.uniform"
        ],
        [
            "IMPORT-OBJECTS.tsv",
            "43ffa7c9187acd20b703e1ff7b76a08c1806bd81",
            211
        ],
        [
            "UPSTREAM-WARNING-OBJECTS.tsv",
            "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
            0
        ]
    ],
    "zigzag": [
        "ZigzagConjecture10",
        [
            "Response.Zigzag.conjecture10",
            "Response.Zigzag.zigzag_upper",
            "Response.Zigzag.zigzag_lower"
        ],
        [
            "IMPORT-OBJECTS.tsv",
            "5538f68415be10d8301d050112d57146300eea05",
            734
        ],
        [
            "UPSTREAM-WARNING-OBJECTS.tsv",
            "ba14482d7adaef20c7611d6658d5447c4c55c8ba",
            5
        ]
    ]
}


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def project_bytes(path):
    if not member_path(path):
        raise ValueError(f"Expected a project-relative path: {path}")
    source = ROOT / path
    if not source.is_file() or source.is_symlink() or not source.resolve().is_relative_to(ROOT):
        raise ValueError(f"Missing or external source in export: {path}")
    return source.read_bytes()


class Snapshot:
    def __init__(self, head):
        self.rev = None
        self.tree = None
        self.prefix = ""
        if head:
            self.rev = git(ROOT, "rev-parse", "--verify", "HEAD^{commit}").decode("ascii").strip()
            self.prefix = git(ROOT, "rev-parse", "--show-prefix").decode("utf-8").rstrip("\n")
            self.tree = {}
            for row in git(ROOT, "ls-tree", "--full-tree", "-r", "-z", self.rev).split(b"\0"):
                if row:
                    head, raw_path = row.split(b"\t", 1)
                    mode, kind, oid = head.decode("ascii").split()
                    path = raw_path.decode("utf-8", errors="surrogateescape")
                    if kind == "blob" and mode in {"100644", "100755"} and path.startswith(self.prefix):
                        self.tree[path[len(self.prefix):]] = oid

    def read(self, path, expected):
        if not member_path(path):
            raise ValueError(f"Expected a project-relative path: {path}")
        if self.rev is not None:
            if self.tree.get(path) != expected:
                raise ValueError(f"Source path or blob mismatch in HEAD: {path}")
            data = git(ROOT, "show", f"{self.rev}:{self.prefix}{path}")
        else:
            data = project_bytes(path)
        if blob(data) != expected:
            raise ValueError(f"Source bytes do not match manifest: {path}")
        return data


def plan_objects(snapshot, lane):
    def manifest(spec):
        filename, h, count = spec
        path = f"proofs/{lane}/{filename}"
        entries = read_manifest(snapshot.read(path, h), path)
        if len(entries) != count:
            raise ValueError(f"Incorrect number of entries: {path}")
        return entries

    endpoint, _, source_spec, warning_spec = LANES[lane]
    closure = manifest(source_spec)
    warnings = manifest(warning_spec)
    sources = {}
    for path, oid in closure.items():
        if snapshot.tree is not None and snapshot.tree.get(path) != oid:
            raise ValueError(f"Source path or blob mismatch: {path}")
        if not path.endswith(".lean"):
            raise ValueError(f"Expected a Lean source: {path}")
        if path.startswith("Response/"):
            name = path[:-5].replace("/", ".")
        elif Path(path).parent == Path("proofs") / lane:
            name = Path(path).stem
        else:
            raise ValueError(f"Unexpected module root: {path}")
        if not DECLARATION.fullmatch(name) or name in sources:
            raise ValueError(f"Invalid or duplicate local module: {name}")
        sources[name] = path
    if endpoint not in sources:
        raise ValueError(f"Missing endpoint: {endpoint}")
    for path, oid in warnings.items():
        if not path.startswith("Response/") or closure.get(path) != oid:
            raise ValueError(f"Warning exception is not an exact inherited source: {path}")
    return sources, closure, set(warnings)


def source_graph(endpoint, sources, read_source):
    graph, contents, visiting = {}, {}, set()

    def visit(name):
        if name in graph or name.split(".")[0] in EXTERNAL:
            return
        if name in visiting:
            raise ValueError(f"Import cycle through {name}")
        if name not in sources:
            raise ValueError(f"Missing local module: {name}")
        visiting.add(name)
        source = read_source(sources[name])
        contents[name] = source
        imports = IMPORT.findall(source.decode("utf-8").replace("\r\n", "\n"))
        for dep in imports:
            visit(dep)
        visiting.remove(name)
        graph[name] = [d for d in imports if d in graph]

    visit(endpoint)
    if not graph:
        raise ValueError("No project imports")
    return graph, contents


def plan_sources(snapshot, lane):
    sources, closure, relaxed = plan_objects(snapshot, lane)
    graph, contents = source_graph(LANES[lane][0], sources, lambda p: snapshot.read(p, closure[p]))
    if graph.keys() != sources.keys():
        raise ValueError("Manifest contains unreachable modules: " +
                         ", ".join(sorted(sources.keys() - graph.keys())))
    return sources, graph, contents, relaxed


def replay_spin_glass(build, driver, paths, count, endpoints):
    """Recheck the local objects outside the environment of the import audit."""
    print("Replaying the spin-glass declarations in the Lean kernel.", flush=True)
    checker = build / "checker" / "SpinGlassReplay.lean"
    checker.parent.mkdir()
    checker.write_bytes(driver)
    # Import external dependencies only. Read the local objects as module data.
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths[1:])), LEAN_NUM_THREADS="1")
    run = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--run", checker, build, str(count), *endpoints],
        cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8"
    )
    (build / "KernelReplay.log").write_text(run.stdout, encoding="utf-8")
    if run.returncode:
        print(run.stdout, flush=True)
        run.check_returncode()
    stats = json.loads(run.stdout.splitlines()[-1])
    rows = sorted((build / "KernelNames.tsv").read_text(encoding="utf-8").splitlines())
    imported = sorted((build / "AuditNames.tsv").read_text(encoding="utf-8").splitlines())
    if rows != imported:
        raise ValueError("Kernel replay and import audit disagree on declaration names or kinds")
    if (any(row[:2] not in {"C\t", "T\t"} or len(row) < 3 or "\t" in row[2:] for row in rows)
            or len({row[2:] for row in rows}) != len(rows)):
        raise ValueError("Malformed or duplicate kernel declaration names")
    theorems = {row[2:] for row in rows if row.startswith("T\t")}
    if not theorems.issuperset(endpoints) or len(set(endpoints)) != len(endpoints):
        raise ValueError("Missing or duplicate theorem endpoints")
    if (stats["modules"] != count or stats["constants"] != len(rows)
            or stats["theorems"] != len(theorems) or stats["endpoints"] != len(endpoints)
            or stats["records"] != len(rows) + stats["duplicates"]):
        raise ValueError("Kernel replay counts disagree with the audit")
    digest = hashlib.sha256(("\n".join(rows) + "\n").encode("utf-8")).hexdigest()
    print("Kernel replay", json.dumps(stats, sort_keys=True), flush=True)
    print(f"Matched {len(rows)} imported declarations. SHA-256 {digest}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", choices=sorted(LANES))
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages")
    parser.add_argument("--rev", choices=["HEAD", "EXPORT"], default="EXPORT",
                        help="EXPORT (default): exact files next to the script, no Git required for the plan; HEAD: committed files only")
    parser.add_argument("--plan-only", action="store_true",
                        help="Check both manifests and the complete source import graph; no Lean or build files")
    parser.add_argument("-j", type=int, default=1)
    opts = parser.parse_args()
    if opts.j < 1:
        parser.error("Expected a positive job count")
    endpoint, opts.check_decl, _, _ = LANES[opts.paper]
    opts.modules = [endpoint]
    view = Snapshot(opts.rev == "HEAD")
    rev = view.rev or "EXPORT"
    sources, graph, contents, relaxed = plan_sources(view, opts.paper)
    driver = view.read(*SPIN_REPLAY) if opts.paper == "spin-glass" else None
    print(f"{rev} {endpoint}: {len(graph)} exact source modules, {len(relaxed)} hash-scoped warning exceptions",
          flush=True)
    if opts.plan_only:
        return

    packages = opts.packages.resolve()
    mathlib = packages / "mathlib"
    if git(mathlib, "rev-parse", "HEAD").decode().strip() != MATHLIB:
        raise SystemExit(f"Expected Mathlib at {MATHLIB}")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if f"version {LEAN_VERSION}," not in version or f"commit {LEAN_COMMIT}" not in version:
        raise SystemExit(f"Expected Lean {LEAN_VERSION} at {LEAN_COMMIT}, got {version}")
    (ROOT / ".lake").mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix="proof-", dir=ROOT / ".lake"))
    print(version.strip(), rev, build, sep="\n", flush=True)
    deps = json.loads((mathlib / "lake-manifest.json").read_text(encoding="utf-8"))
    names = ["mathlib"] + [p["name"] for p in deps["packages"]]
    paths = [build] + [packages / n / ".lake/build/lib/lean" for n in names]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

    for name, source in contents.items():
        dest = (build / Path(*name.split("."))).with_suffix(".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(source)

    def compile_module(name):
        src = Path(*name.split(".")).with_suffix(".lean")
        print("Checking", name, flush=True)
        strict = [] if sources.get(name) in relaxed else ["-DwarningAsError=true"]
        subprocess.run(["lean", "-j1", *strict, "-o", src.with_suffix(".olean"), src],
                       cwd=build, env=env, check=True)

    done = set()
    with concurrent.futures.ThreadPoolExecutor(opts.j) as pool:
        running = {}
        while len(done) < len(graph):
            for name, deps in graph.items():
                if len(running) >= opts.j:
                    break
                if name not in done and name not in running.values() and done.issuperset(deps):
                    running[pool.submit(compile_module, name)] = name
            finished, _ = concurrent.futures.wait(
                running, return_when=concurrent.futures.FIRST_COMPLETED
            )
            for future in finished:
                future.result()
                done.add(running.pop(future))

    print(f"Compiled {len(done)} modules. Checking independent import.", flush=True)
    imports = "".join(f"import {m}\n" for m in opts.modules)
    module_names = ", ".join(
        "`" + name for name in graph
        if opts.paper == "spin-glass" or not name.startswith("Response.")
    )
    if opts.paper == "spin-glass":
        endpoint_names = ", ".join("`" + name for name in opts.check_decl)
        audit = SPIN_AUDIT.replace("EXTRA_MODULES", module_names).replace(
            "SPIN_ENDPOINTS", endpoint_names
        )
    else:
        audit = AUDIT.replace("EXTRA_MODULES", module_names)
    endpoints = "".join(f"#check {n}\n#print axioms {n}\n" for n in opts.check_decl)
    (build / "AuditRelease.lean").write_text(imports + audit + endpoints, encoding="utf-8")
    compile_module("AuditRelease")
    if driver is not None:
        replay_spin_glass(build, driver, paths, len(graph), opts.check_decl)


if __name__ == "__main__":
    main()

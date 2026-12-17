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
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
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
SPIN_AUDIT = """
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let wanted : Array Name := #[EXTRA_MODULES]
  let endpoints : Array Name := #[SPIN_ENDPOINTS]
  if wanted.isEmpty || endpoints.isEmpty then throwError "Empty audit plan"
  for mod in wanted do
    unless env.header.moduleNames.contains mod do
      throwError "Planned module {mod} was not imported"
  for name in endpoints do
    let some info := env.find? name | throwError "Unknown endpoint {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Unknown origin of {name}"
    let mod := env.header.moduleNames[idx]!
    unless wanted.contains mod do
      throwError "Endpoint {name} belongs to unplanned module {mod}"
    unless info.isTheorem do
      throwError "Endpoint {name} in {mod} is not a theorem declaration"
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut mods : NameSet := {}
  let mut theoremMods : NameSet := {}
  let mut seen : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx]!
    unless wanted.contains mod do continue
    mods := mods.insert mod
    constants := constants + 1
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
            "18fd35116f20b2cb43a25711d38a3572a56162e1",
            911
        ],
        [
            "UPSTREAM-WARNING-OBJECTS.tsv",
            "e075dad16f40c68e80c04c5b5146295a1cdfcdaa",
            369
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
            "5158e819528f5b12824d95499d20920f204a45ac",
            917
        ],
        [
            "UPSTREAM-WARNING-OBJECTS.tsv",
            "fa433d3e94f136115e756f7eff7b43dc5730bf49",
            759
        ]
    ],
    "spin-glass": [
        "SpinGlass",
        [
            "SpinChain.low_temperature",
            "SpinChain.two_regimes",
            "SpinChain.expect_energy",
            "SpinChain.high_temperature",
            "SpinChain.order",
            "SpinChain.order_all",
            "SpinChain.order_independent",
            "SignedProof.signed",
            "LocalField.positive",
            "InfiniteExterior.all_exteriors_ae",
            "BoundaryTail.nonmerging",
            "OriginSection.fixed_site",
            "ChainBoundary.prob",
            "FiniteField.std_prob",
            "GaussianMeasure.probability",
            "GaussianPairLaw.centered_prob",
            "GaussianPairLaw.law_prob",
            "GaussianPairLaw.triple_prob",
            "FVOrder.theorem_four",
            "HEA.limits",
            "FVTerminal.Triangle.obstruction",
            "BorelTilt.signed_full",
            "BorelTilt.positive_full",
            "FVChaos.oscillation",
            "HEA.high_temperature",
            "FVOrder.separation",
            "FVGibbs.reversal",
            "PowerTilt.power_full",
            "PowerTilt.power",
            "PriorCode.appendix",
            "FVTail.maximal",
            "GaussianOrder.theorem_one",
            "FVGibbs.theorem_five",
            "FVGibbs.gaussian",
            "FVGibbs.Gibbs.exterior",
            "FVGibbs.DLR.integral",
            "FVRate.joint_independent",
            "FVTail.maximal_tail",
            "SharpHot.graph",
            "SharpHot.susceptibility",
            "SharpHot.chain",
            "Transitive.uniform",
            "FVGibbs.on_exhaustion",
            "FVGibbs.single_cylinders",
            "FVGibbs.finite_balance",
            "FVGibbs.limit_balance",
            "FVGibbs.gibbs_of_balance",
            "FVGibbs.reverse_gibbs",
            "FVGibbs.real_minus",
            "Transitive.cycle",
            "Transitive.tree",
            "QuantitativeTilt.threshold",
            "QuantitativeTilt.rate",
            "QuantitativeTilt.centered",
            "QuantitativeTilt.change_of_scale",
            "QuantitativeTilt.local_estimate",
            "QuantitativeSigned.signs",
            "QuantitativeSigned.differentiate",
            "QuantitativeSigned.translate",
            "QuantitativeSigned.shift",
            "QuantitativeSigned.ibp",
            "QuantitativeSigned.weighted",
            "QuantitativeSigned.negative_part",
            "QuantitativeSigned.residual_comparison",
            "QuantitativeSigned.differential",
            "QuantitativeTilt.soft_max",
            "QuantitativePairs.susceptibility_independent",
            "QuantitativeChain.tensor_q",
            "QuantitativeChain.tensor_unit",
            "QuantitativeChain.cross_independent",
            "QuantitativeChain.summable",
            "QuantitativeChain.independent",
            "QuantitativeChain.majorant",
            "QuantitativeChainLoss.lengths",
            "QuantitativeChainLoss.loss_pointwise",
            "QuantitativeChainLoss.lossbound_independent",
            "QuantitativeChainLoss.stable",
            "QuantitativeChainLoss.internal",
            "QuantitativeChainLoss.no_duplicates",
            "QuantitativeChainLoss.telescope",
            "QuantitativeChainLoss.sum_intervals",
            "QuantitativeChainLoss.path_average",
            "SharpHot.conditional_zero",
            "SharpHot.edge_slope",
            "SharpHot.individual",
            "SharpHot.chain_susceptibility",
            "GaussianGap.magnetic_identity",
            "GaussianGap.negative",
            "GaussianGap.quantitative",
            "GaussianGap.uniform",
            "GaussianGap.all_lengths",
            "HEA.reduction",
            "QuantitativeHEA.series_bound",
            "QuantitativeHEA.loss_bound",
            "QuantitativeHEA.geometric",
            "QuantitativeHEA.variance",
            "QuantitativeHEA.high_temperature",
            "QuantitativeHEA.descendant_average",
            "FVCompare.finite_second",
            "FVCompare.crossing_of_shrink",
            "FVCompare.crossing",
            "FVRateLoss.rectangle",
            "FVRateLoss.large",
            "FVRateLoss.rate",
            "FVRate.terminal_independent",
            "FVTerminal.concentration_bound",
            "FVTerminal.concentration_sqrt",
            "FVTerminal.edge_concentration",
            "FVTerminal.Triangle.ties",
            "FVTerminal.Triangle.probability",
            "FVExterior.negative_limit",
            "FVExterior.magnetization_large",
            "FVExterior.weak_uniqueness",
            "FVGibbs.conditional",
            "FVGibbs.oscillation_integrals",
            "FVGibbs.threshold",
            "Disorder.finite_variance",
            "FVConditional.release",
            "FVConditional.dilation",
            "FVConditional.rectangle",
            "PriorCode.obstruction",
            "QuantitativeHEA.grouped_telescope",
            "QuantitativeHEA.faster_series",
            "FVFlexible.estimate",
            "FVFlexible.power",
            "FVFlexible.power_cap",
            "LegacyCode.appendix",
            "LegacyCode.Design.both",
            "LegacyCode.Design.path_count",
            "LegacyCode.Design.energy_distance",
            "LegacyCode.Design.linear_maximum",
            "LegacyCode.Design.thermal_lower",
            "LegacyCode.Design.linear_energy",
            "LegacyCode.Design.obstruction",
            "FVRank.covariance",
            "FVRank.lower",
            "FVRank.finite_bias",
            "Multiaffine.nonzero",
            "Multiaffine.chain",
            "FVGibbs.Metastate.properties",
            "FVGibbs.Metastate.threshold",
            "FVGibbs.Metastate.gaussian_threshold",
            "FVGibbs.Metastate.Result.asymmetric",
            "FVGibbs.Metastate.joint_limit",
            "FVGibbs.Metastate.support_cluster",
            "FVGibbs.Metastate.conditional_gibbs",
            "FVGibbs.Metastate.conditional_reversal",
            "FVGibbs.Metastate.joint_reversal",
            "FVGibbs.Metastate.mass_lower",
            "FVGibbs.Metastate.integral_code",
            "FVGibbs.Metastate.covariance_mass",
            "FVGibbs.Metastate.covariance",
            "FVGibbs.Metastate.integral_T",
            "FVGibbs.Metastate.T_plus_eventually",
            "FVGibbs.Metastate.maximal_tail",
            "FVGibbs.Metastate.Sites.pair_transfer",
            "FVGibbs.Metastate.Sites.all_sites",
            "FVGibbs.Metastate.Sites.statistics",
            "FVGibbs.Metastate.Sites.threshold",
            "OriginalBounds.rectangle",
            "OriginalBounds.large",
            "OriginalBounds.joint",
            "Scales.D_antitone",
            "Scales.D_tail",
            "Scales.series_tendsto",
            "HEA.telescope",
            "HEA.sum_expected",
            "FVTerminal.atomless",
            "FVTerminal.terminal_sq",
            "FVTerminal.terminal",
            "FVOrder.nonempty_values",
            "GaussianOrder.nonempty_values",
            "FVGibbs.Metastate.on_witness",
            "FVGibbs.Metastate.exchange_preserving",
            "FVGibbs.Metastate.exchange_limit",
            "FVGibbs.Metastate.act",
            "FVGibbs.Metastate.T_reverse",
            "FVGibbs.Metastate.T_inverse",
            "FVGibbs.Metastate.T_compose",
            "FVGibbs.Metastate.continuous_T",
            "PowerTilt.soft_power",
            "PowerTilt.finite_power",
            "BorelTilt.pair_limit",
            "QuantitativeChainLoss.chain_loss",
            "Transitive.cycle_row",
            "Transitive.tree_row"
        ],
        [
            "IMPORT-OBJECTS.tsv",
            "07ea34f7560bef0b4af70709bb7708ba789bd226",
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
            "053d2d14aaf878541ec85281a212c2fdb869d215",
            734
        ],
        [
            "UPSTREAM-WARNING-OBJECTS.tsv",
            "7df173cd4b701c0968da5f685dfa24dc151f7e85",
            143
        ]
    ]
}


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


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
            p = ROOT / path
            if not p.is_file() or p.is_symlink() or not p.resolve().is_relative_to(ROOT):
                raise ValueError(f"Missing or external source in export: {path}")
            data = p.read_bytes()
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


def plan_sources(snapshot, lane):
    sources, closure, relaxed = plan_objects(snapshot, lane)
    requested = [LANES[lane][0]]
    graph, contents, visiting = {}, {}, set()

    def visit(name):
        if name in graph or name.split(".")[0] in EXTERNAL:
            return
        if name in visiting:
            raise ValueError(f"Import cycle through {name}")
        if name not in sources:
            raise ValueError(f"Missing local module: {name}")
        visiting.add(name)
        source = snapshot.read(sources[name], closure[sources[name]])
        contents[name] = source
        imports = IMPORT.findall(source.decode("utf-8").replace("\r\n", "\n"))
        for dep in imports:
            visit(dep)
        visiting.remove(name)
        graph[name] = [d for d in imports if d in graph]

    for name in requested:
        visit(name)
    if graph.keys() != sources.keys():
        raise ValueError("Manifest contains unreachable modules: " +
                         ", ".join(sorted(sources.keys() - graph.keys())))
    if not graph:
        raise ValueError("No project imports")
    return sources, graph, contents, relaxed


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
    print(f"{rev} {endpoint}: {len(graph)} exact source modules, {len(relaxed)} hash-scoped warning exceptions",
          flush=True)
    if opts.plan_only:
        return

    packages = opts.packages.resolve()
    mathlib = packages / "mathlib"
    if git(mathlib, "rev-parse", "HEAD").decode().strip() != MATHLIB:
        raise SystemExit(f"Expected Mathlib at {MATHLIB}")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if "version 4.34.1," not in version:
        raise SystemExit(f"Expected Lean 4.34.1, got {version}")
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


if __name__ == "__main__":
    main()

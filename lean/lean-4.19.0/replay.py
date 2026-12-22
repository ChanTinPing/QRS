"""Run with lake env python replay.py from lean/lean-4.19.0 (Python 3.10+)."""
import argparse
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
SRC = HERE / "Sources"
CONTINUATION = HERE / "Continuation" / "Sources"
# Follow the same provider as Lake for the overlapping host module and
# use the continuation-only proof of degree_gate_arbitrary_fork_decode.
COMPAT = {
    "BookPrivateCavitySameMStaticTrueDegreeGateHostArbitraryEnds",
    "BookPrivateCavitySameMStaticTrueDegreeGateHostArbitraryForkDecodeCompat",
}


def source_dir(mod):
    return CONTINUATION if mod in COMPAT else SRC


STRICT_REPLAY = runpy.run_path(str(HERE / "Continuation" / "replay.py"))
parse_imports = STRICT_REPLAY["imports"]
PIN = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
SAMPLE = "JSP960.CriticalQuery.FixedSample."
ROOTS = {
    "BookJointSurvivalUniformDeletionTheorem": [
        "JSP960.BookJointSurvival.Timeline.uniformDeletion_max_common_neighbours"],
    "CriticalQueryActualLateNativeCriticalSignedComplete": [
        SAMPLE + "native_0795_uniform_deletion_critical"],
    "CriticalQueryActualLateNativeCriticalNominalSignedComplete": [
        SAMPLE + "native_0795_uniform_deletion_nominal_critical"],
    "JSP960CriticalGrowingWindowEndpoints": [
        SAMPLE + "native_0795_uniform_deletion_explicit_growing_padded",
        SAMPLE + "native_0795_uniform_explicit_growing_padded_deterministic_mask_tv"],
    "JSP960SupercriticalQueryContrastEndpoints": [
        SAMPLE + "native_actual_fixed_supercritical_tv_tends_one",
        SAMPLE + "native_actual_37_degree_filter_tv_tends_one"],
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def order(roots):
    todo, deps = list(roots), {}
    while todo:
        mod = todo.pop()
        if mod in deps:
            continue
        path = source_dir(mod) / (mod + ".lean")
        src = path.read_text(encoding="utf-8-sig")
        deps[mod] = []
        for dep in parse_imports(src, path):
            if dep.split(".")[0] in {"Lean", "Std", "Mathlib", "Init", "Batteries", "Qq", "Aesop", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Plausible", "Cli"}:
                continue
            deps[mod].append(dep)
            todo.append(dep)
    return list(graphlib.TopologicalSorter(deps).static_order())


def check_axioms(report, names):
    for name in names:
        match = re.search("'" + re.escape(name) + r"'\s+depends on axioms:\s*\[([^\]]*)\]", report)
        if not match or set(map(str.strip, match[1].split(","))) - STANDARD:
            raise SystemExit("Missing or nonstandard axiom report for " + name)


def checkpoint_plan(roots):
    """Make the exact same base closure as the cold CLI, with source hashes."""
    modules = order(roots)
    names = frozenset(modules)
    local, public = {}, set()
    for name in modules:
        source = source_dir(name) / (name + ".lean")
        data = source.read_bytes()
        dependencies = parse_imports(data.decode("utf-8-sig"), source)
        local[name] = source.parent, source, hashlib.sha256(data).hexdigest(), dependencies
        public.update(dep for dep in dependencies if dep not in names)
    plan = SimpleNamespace(local=local, order=modules, remote=public)
    digest = STRICT_REPLAY["hash_json"](
        sorted((name, local[name][2], local[name][3]) for name in modules))
    return plan, digest


def check_unshadowed_dir(objects, plan):
    parts = STRICT_REPLAY["PARTS"]
    wanted = {STRICT_REPLAY["module_path"](name, part) for name in plan.order for part in parts}
    for path in objects.rglob("*"):
        if path.is_symlink():
            raise SystemExit(f"Symbolic link in checkpoint (could shadow an import): {path}")
        if path.name.endswith(parts) and path.relative_to(objects) not in wanted:
            raise SystemExit(f"Unexpected object in checkpoint (could shadow an import): {path}")


def check_checkpoint_receipts(plan, objects, external):
    verified = {}
    for name in plan.order:
        _, _, source_hash, dependencies = plan.local[name]
        fingerprint = STRICT_REPLAY["hash_json"]([external, name, source_hash,
            [(dep, verified[dep] if dep in plan.local else "public") for dep in dependencies]])
        if not STRICT_REPLAY["reusable"](plan, name, objects, fingerprint):
            raise SystemExit(f"Missing or changed strict receipt at {name}")
        verified[name] = fingerprint


def verify_checkpoint(roots, objects, mathlib):
    """Revalidate a checkpoint; compile only objects without current strict receipts."""
    lean_path = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    lean = lean_path / ("lean.exe" if os.name == "nt" else "lean")
    objects, mathlib = objects.resolve(), mathlib.resolve()
    plan, digest = checkpoint_plan(roots)
    public, identity = STRICT_REPLAY["public_environment"](lean, mathlib, None)
    inputs = [SRC, HERE / "Continuation" / "Sources", *public]
    if any(objects.is_relative_to(root.resolve()) or root.resolve().is_relative_to(objects)
           for root in inputs):
        raise SystemExit("Checkpoint directory must be separate from source and public object directories")
    for name in plan.remote:
        part = STRICT_REPLAY["module_path"](name, ".olean")
        if not any((root / part).is_file() for root in public):
            raise SystemExit(f"Missing pinned public import {name}")
    with STRICT_REPLAY["lock_at"](objects / ".replay.lock"):
        check_unshadowed_dir(objects, plan)
        marker = objects / "checkpoint-axioms.txt"
        marker.unlink(missing_ok=True)
        external = STRICT_REPLAY["external_fingerprint"](lean, public)
        receipt = {"schema": STRICT_REPLAY["SCHEMA"], "external": external, "roots": roots,
                   **identity, "source_manifest": digest}
        (objects / "environment.json").write_text(json.dumps(receipt, indent=2) + '\n', encoding="utf-8")
        print("Strict checkpoint mode: reusable receipts are revalidated; this is not a cold replay.",
              flush=True)
        STRICT_REPLAY["run_plan"](plan, lean, public, objects, receipt, False, 1, 3500, False)
        check_unshadowed_dir(objects, plan)
        check_checkpoint_receipts(plan, objects, external)
        names = [name for root in roots for name in ROOTS[root]]
        prompt = "".join(f"import {root}\n" for root in roots)
        prompt += "".join(f"#print axioms {name}\n" for name in names)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, *public])))
        report = subprocess.check_output([str(lean), *STRICT_REPLAY["STRICT"], "--stdin"],
                                         input=prompt, env=env, encoding="utf-8")
        check_axioms(report, names)
        new_plan, new_digest = checkpoint_plan(roots)
        if digest != new_digest or plan != new_plan:
            raise SystemExit("Checkpoint sources or imports changed during verification")
        if STRICT_REPLAY["external_fingerprint"](lean, public) != external:
            raise SystemExit("Pinned public artifacts changed during verification")
        check_unshadowed_dir(objects, plan)
        check_checkpoint_receipts(plan, objects, external)
        marker.write_text(report, encoding="utf-8")
        print(report, end="" if report.endswith('\n') else '\n')

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", action="store_true", help="Only inspect the import graph")
    parser.add_argument("--root", choices=ROOTS, action="append")
    parser.add_argument("--checkpoint", type=Path,
                        help="Revalidate cached strict objects and build any missing proof objects")
    parser.add_argument("--mathlib", type=Path, default=HERE / ".lake" / "packages" / "mathlib",
                        help="Pinned Mathlib checkout for --checkpoint")
    args = parser.parse_args()
    roots = args.root or list(ROOTS)
    modules = order(roots)
    print(f"{len(modules)} source modules, {len(roots)} roots", flush=True)
    if args.plan:
        return
    if args.checkpoint is not None:
        try:
            verify_checkpoint(roots, args.checkpoint, args.mathlib)
        except STRICT_REPLAY["ReplayError"] as exc:
            raise SystemExit(str(exc)) from exc
        return
    if "6be762c4573d467cf3159beda61a8e74cc269a36" not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Expected the Lean 4.37.1 release")
    pkgs = json.loads((HERE / "lake-manifest.json").read_text(encoding="utf8"))["packages"]
    if not any(p["name"] == "mathlib" and p["rev"] == PIN for p in pkgs):
        raise SystemExit("Check the Mathlib revision")
    build = HERE / ".lake"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([tmp, env.get("LEAN_PATH", "")])
        for i, mod in enumerate(modules, 1):
            print(f"[{i}/{len(modules)}] {mod}", flush=True)
            src = source_dir(mod)
            subprocess.run(["lean", "-DwarningAsError=true", "-R", str(src),
                            "-o", str(Path(tmp) / (mod + ".olean")), str(src / (mod + ".lean"))],
                           env=env, check=True)
        names = [n for r in roots for n in ROOTS[r]]
        audit = Path(tmp) / "EndpointAudit.lean"
        audit.write_text("".join("import " + r + "\n" for r in roots)
                         + "".join("#print axioms " + n + "\n" for n in names), encoding="utf8")
        report = subprocess.check_output(["lean", "-DwarningAsError=true", str(audit)],
                                         env=env, encoding="utf8")
        print(report)
        check_axioms(report, names)


if __name__ == "__main__":
    main()

"""Run with lake env python replay.py from lean/lean-4.19.0 (Python 3.10+)."""
import argparse
import graphlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE / "Sources"
PIN = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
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
        path = SRC / (mod + ".lean")
        src = path.read_text(encoding="utf-8-sig")
        deps[mod] = set()
        for line in re.findall(r"^[ \t]*import[ \t]+([^\n]+)", src, re.M):
            for dep in line.partition("--")[0].split():
                if dep.split(".")[0] in {"Lean", "Std", "Mathlib", "Init", "Batteries", "Qq", "Aesop"}:
                    continue
                deps[mod].add(dep)
                todo.append(dep)
    return list(graphlib.TopologicalSorter(deps).static_order())


def check_axioms(report, names):
    for name in names:
        match = re.search("'" + re.escape(name) + r"'\s+depends on axioms:\s*\[([^\]]*)\]", report)
        if not match or set(map(str.strip, match[1].split(","))) - STANDARD:
            raise SystemExit("Missing or nonstandard axiom report for " + name)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", action="store_true", help="Only inspect the import graph")
    parser.add_argument("--root", choices=ROOTS, action="append")
    args = parser.parse_args()
    roots = args.root or list(ROOTS)
    modules = order(roots)
    print(f"{len(modules)} source modules, {len(roots)} roots", flush=True)
    if args.plan:
        return
    if "6caaee842e94" not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Expected the Lean 4.19.0 release")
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
            subprocess.run(["lean", "-DwarningAsError=true", "-R", str(SRC),
                            "-o", str(Path(tmp) / (mod + ".olean")), str(SRC / (mod + ".lean"))],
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

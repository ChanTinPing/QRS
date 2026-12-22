#!/usr/bin/env python3
"""Audit the three JSP960 endpoints and the two bridges to the manuscript."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import check_receipts
import replay


NATIVE_ENDPOINTS = "TrueFourCycleNativeTerminalEndpoints"
SUPPLEMENTS = {
    "UniformDeletionLaw": "JSP960.BookPrivateCavity.SameM.actualPhysicalStaticLaw_eq_uniformDeletion",
    "JSP960EndpointNormalization": "JSP960.BookPrivateCavity.SameM.physicalCenteredC4Ratio_eq_manuscript",
}
TARGETS = (
    *((NATIVE_ENDPOINTS, "JSP960.TrueFourCycle." + name) for name in replay.TARGETS),
    *SUPPLEMENTS.items(),
)


def audit_source(imports, targets):
    header = "".join(f"import {name}\n" for name in imports)
    checks = ",\n    ".join(f"(`{module}, `{name})" for module, name in targets)
    return header + f"""
open Lean Elab Command

set_option maxHeartbeats 0 in
run_elab
  let env ← getEnv
  let expected := [`propext, `Classical.choice, `Quot.sound]
  for (moduleName, declName) in [
    {checks}] do
    match env.find? declName with
    | some (.thmInfo _) => pure ()
    | _ => throwError "expected a theorem named {{declName}}"
    let some idx := env.getModuleIdxFor? declName
      | throwError "missing provider for {{declName}}"
    unless env.allImportedModuleNames[idx.toNat]? == some moduleName do
      throwError "expected {{declName}} to come from {{moduleName}}"
    let axioms ← collectAxioms declName
    unless axioms.size == expected.length && expected.all axioms.contains do
      throwError "{{declName}} has unexpected axioms {{axioms.toList}}, expected {{expected}}"
    logInfo m!"theorem {{declName}} from {{moduleName}} depends on {{expected}}"
"""


def run_lean(lean, search_path, args, source=None):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search_path)),
               LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="1")
    result = subprocess.run([str(lean), *replay.STRICT, *args], env=env, input=source,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf8", errors="replace").strip()
    if result.returncode:
        raise replay.ReplayError(f"Lean exited with status {result.returncode}\n{output}")
    return output


def require_complete(plan, stamps, objects):
    missing = [name for name in plan.order if name not in stamps]
    if missing:
        raise replay.ReplayError(
            f"incomplete replay with {len(stamps)}/{len(plan.order)} valid receipts. "
            f"First missing module is {missing[0]}.")
    expected = {replay.module_path(name, ext)
                for name, stamp in stamps.items() for ext in stamp["artifacts"]}
    for path in objects.rglob("*"):
        ext = next((ext for ext in replay.PARTS if path.name.endswith(ext)), None)
        if ext is None:
            continue
        relative = path.relative_to(objects)
        # Scratch directories such as .build-* cannot resolve as Lean modules.
        module = ".".join((*relative.parent.parts, relative.name[:-len(ext)]))
        if replay.MOD.fullmatch(module) and relative not in expected:
            raise replay.ReplayError(f"unreceipted object on replay search path {path}")


def read_supplements(plan):
    supplements = {}
    for module in SUPPLEMENTS:
        if module in plan.local:
            raise replay.ReplayError(f"supplement shadows replay module {module}")
        path = replay.HERE / replay.module_path(module, ".lean")
        source = path.read_bytes()
        imports = replay.imports(source.decode("utf8"), path)
        supplements[module] = (source, imports)
    return supplements


def run_audit(lean, mathlib, archives, objects):
    if not objects.is_dir():
        raise replay.ReplayError(f"missing replay object directory {objects}")
    with replay.lock_at(objects / ".replay.lock"):
        recorded, plan, stamps = check_receipts.verify(objects)
        require_complete(plan, stamps, objects)
        supplements = read_supplements(plan)
        public, identity = replay.public_environment(lean, mathlib, archives)
        for key, value in identity.items():
            if recorded.get(key) != value:
                raise replay.ReplayError(f"recorded public environment differs at {key}")
        external = replay.external_fingerprint(lean, public)
        if recorded.get("external") != external:
            raise replay.ReplayError("public object fingerprint differs from the replay")

        public_imports = {"Lean", *plan.remote}
        for _, imports in supplements.values():
            public_imports.update(name for name in imports if name not in plan.local)
        for name in sorted(public_imports):
            if not any((path / replay.module_path(name, ".olean")).is_file() for path in public):
                raise replay.ReplayError(f"missing public object {name}")

        with tempfile.TemporaryDirectory(prefix=".endpoint-audit-", dir=objects) as directory:
            scratch = Path(directory)
            for module, (source, _) in supplements.items():
                path = scratch / replay.module_path(module, ".lean")
                dest = scratch / replay.module_path(module, ".olean")
                path.write_bytes(source)
                run_lean(lean, [objects, *public], [f"--root={scratch}", "-o", str(dest), str(path)])
                is_module, _ = replay.source_header(source.decode("utf8"), path)
                replay.artifact_hashes(dest, is_module)
            source = audit_source(["Lean", replay.ROOT, *supplements], TARGETS)
            report = run_lean(lean, [scratch, objects, *public], ["--stdin"], source.encode("utf8"))

        if replay.external_fingerprint(lean, public) != external:
            raise replay.ReplayError("public object fingerprint changed during the audit")
        if (replay.sha_file(replay.HERE / "MODULES.tsv") != recorded["source_manifest"]
                or replay.Closure().local != plan.local or read_supplements(plan) != supplements):
            raise replay.ReplayError("sources changed during the audit")
        print(f"Verified {len(stamps)} receipt chains with public fingerprint {external}.")
        print(report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan-only", action="store_true")
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--mathlib", type=Path)
    parser.add_argument("--archives", type=Path, help="source archives used for the replay, if applicable")
    parser.add_argument("--objects", type=Path)
    args = parser.parse_args()
    if not args.plan_only and not all((args.lean, args.mathlib, args.objects)):
        parser.error("provide --lean, --mathlib and --objects")

    try:
        if args.plan_only:
            plan = replay.Closure()
            read_supplements(plan)
            print(f"{len(plan.order)} pinned modules, {len(plan.remote)} direct public imports")
            for module, name in TARGETS:
                print(f"{module}\t{name}")
        else:
            run_audit(args.lean.resolve(), args.mathlib.resolve(), args.archives, args.objects.resolve())
    except (replay.ReplayError, OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Endpoint audit failed.\n{exc}\n")


if __name__ == "__main__":
    sys.setrecursionlimit(25000)
    main()

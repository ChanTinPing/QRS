#!/usr/bin/env python3
"""Kernel-check every JSP960 project object from a complete continuation replay."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import audit_endpoints
import check_receipts
import replay


CHECKER = Path(__file__).resolve().with_name("KernelReplay.lean")


def public_imports(plan, supplements):
    local = set(plan.local) | set(supplements)
    imports = {"Init", *plan.remote}
    for _, dependencies in supplements.values():
        imports.update(name for name in dependencies if name not in local)
    return sorted(imports)


def object_entry(name, root, source, imports):
    path = root / replay.module_path(name, ".olean")
    is_module, _ = replay.source_header(source.read_text(encoding="utf8"), source)
    replay.artifact_hashes(path, is_module)
    return {"moduleName": name, "path": str(path), "sourcePath": str(source), "imports": imports}


def run_checker(lean, public, plan_path, checker, expected):
    # The checker loads only the public baseline through LEAN_PATH. Each private
    # object is read directly from the verified path in the plan.
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, public)),
               LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="1")
    command = [str(lean), *replay.STRICT, "--run", str(checker), str(plan_path)]
    totals = []
    panicked = False
    with subprocess.Popen(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf8", errors="replace") as process:
        try:
            for line in process.stdout:
                panicked |= line.startswith("PANIC")
                if line.startswith("TOTAL\t"):
                    totals.append(line.rstrip().split("\t")[1:])
                else:
                    print(line, end="", flush=True)
            if process.wait():
                raise replay.ReplayError(f"Lean kernel replay exited with status {process.returncode}")
        finally:
            if process.poll() is None:
                process.terminate()
                process.wait()
    if panicked:
        raise replay.ReplayError("Lean reported an internal panic during kernel replay")
    if len(totals) != 1 or len(totals[0]) != 5 or not all(field.isascii() and field.isdecimal()
                                                        for field in totals[0]):
        raise replay.ReplayError("Lean did not report valid kernel replay totals")
    modules, safe, skipped, duplicates, milliseconds = map(int, totals[0])
    if modules != expected or duplicates > safe:
        raise replay.ReplayError("Lean reported inconsistent kernel replay totals")
    return modules, safe, skipped, duplicates, milliseconds


def run_kernel_replay(lean, mathlib, archives, objects):
    if not objects.is_dir():
        raise replay.ReplayError(f"missing replay object directory {objects}")
    with replay.lock_at(objects / ".replay.lock"):
        recorded, plan, stamps = check_receipts.verify(objects)
        audit_endpoints.require_complete(plan, stamps, objects)
        supplements = audit_endpoints.read_supplements(plan)
        public, identity = replay.public_environment(lean, mathlib, archives)
        for key, value in identity.items():
            if recorded.get(key) != value:
                raise replay.ReplayError(f"recorded public environment differs at {key}")
        external = replay.external_fingerprint(lean, public)
        if recorded.get("external") != external:
            raise replay.ReplayError("public object fingerprint differs from the replay")
        imports = public_imports(plan, supplements)
        for name in imports:
            if not any((path / replay.module_path(name, ".olean")).is_file() for path in public):
                raise replay.ReplayError(f"missing public object {name}")

        with tempfile.TemporaryDirectory(prefix=".kernel-replay-", dir=objects) as directory:
            scratch = Path(directory)
            entries = [object_entry(name, objects, plan.local[name][1], plan.local[name][3])
                       for name in plan.order]
            for module, (source, dependencies) in supplements.items():
                path = scratch / replay.module_path(module, ".lean")
                dest = scratch / replay.module_path(module, ".olean")
                path.write_bytes(source)
                audit_endpoints.run_lean(
                    lean, [scratch, objects, *public], [f"--root={scratch}", "-o", str(dest), str(path)])
                entries.append(object_entry(module, scratch, path, dependencies))
            plan_path = scratch / "kernel-plan.json"
            plan_path.write_text(json.dumps({"publicImports": imports, "localObjects": entries}), encoding="utf8")
            checker = scratch / CHECKER.name
            checker_source = CHECKER.read_bytes()
            checker.write_bytes(checker_source)
            modules, safe, skipped, duplicates, milliseconds = run_checker(
                lean, public, plan_path, checker, len(entries))

        if replay.external_fingerprint(lean, public) != external:
            raise replay.ReplayError("public object fingerprint changed during kernel replay")
        if (replay.sha_file(replay.HERE / "MODULES.tsv") != recorded["source_manifest"]
                or replay.Closure().local != plan.local
                or audit_endpoints.read_supplements(plan) != supplements
                or CHECKER.read_bytes() != checker_source):
            raise replay.ReplayError("sources changed during kernel replay")
        print(f"Kernel replay verified {modules} project and bridge modules against public fingerprint {external}.")
        print(f"Checked {safe} safe declarations ({duplicates} duplicate theorem proofs). "
              f"Lean skipped {skipped} unsafe or partial declarations. "
              f"Kernel replay took {milliseconds / 1000:.1f} seconds.")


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
            supplements = audit_endpoints.read_supplements(plan)
            print(f"Kernel replay requires {len(plan.order)} verified project objects and "
                  f"{len(supplements)} bridge objects.")
            print(f"The plan has {len(public_imports(plan, supplements))} direct public baseline imports.")
        else:
            run_kernel_replay(args.lean.resolve(), args.mathlib.resolve(), args.archives, args.objects.resolve())
    except (replay.ReplayError, OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Kernel replay failed.\n{exc}\n")


if __name__ == "__main__":
    sys.setrecursionlimit(25000)
    main()

#!/usr/bin/env python3
"""Exercise the Continuation frontend, receipts and kernel tools on small Lean modules."""
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

import check_kernel
import check_receipts
import replay
from audit_endpoints import require_complete, run_lean
from lean_worker import Worker


FIXTURES = {
    "Leaf": "module\nprivate theorem leafWitness : True := True.intro\n"
            "public theorem Leaf.proof : True := leafWitness\nunsafe def Leaf.unsafeValue : Nat := 3\n",
    "Sample.Bridge": "module\npublic import Leaf\npublic theorem Bridge.proof : True := Leaf.proof\n",
    "Plain": "import Leaf\ntheorem Plain.proof : True := Leaf.proof\n",
    "DuplicatesA": "module\npublic theorem sharedWitness : True := True.intro\n",
    "DuplicatesB": "module\npublic theorem sharedWitness : True := (fun p : True => p) True.intro\n",
}

# Serialize a valid module table with one theorem value of the wrong type.
# This fixture tests the kernel check, not the loader's malformed-file handling.
CORRUPT = r"""import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [source, dest] := args | throw (IO.userError "expected source and destination")
  let p := System.FilePath.mk source
  let q := System.FilePath.mk dest
  let levels := #[OLeanLevel.exported, .server, .private]
  let parts ← readModuleDataParts (levels.map (·.adjustFileName p))
  let some (last, _) := parts.back? | throw (IO.userError "missing fixture data")
  if !last.constants.any (fun ci => ci.name == `sharedWitness) then
    throw (IO.userError "fixture did not serialize the theorem")
  let broken := { last with constants := last.constants.map fun ci =>
    match ci with
    | .thmInfo t => if t.name == `sharedWitness then
        .thmInfo {t with value := mkConst ``Nat.zero}
      else ci
    | _ => ci }
  saveModuleDataParts `DuplicatesB ((levels.zip (parts.map (·.1))).map fun (level, data) =>
    (level.adjustFileName q, if level == .private then broken else data))
"""


def rejected(label, expected, run):
    output = StringIO()
    try:
        with redirect_stdout(output):
            run()
    except replay.ReplayError as exc:
        if expected not in str(exc) + output.getvalue():
            raise AssertionError(f"{label} had an unexpected error:\n{output.getvalue()}") from exc
    else:
        raise AssertionError(f"{label} was accepted")
    print(f"PASS {label}", flush=True)


def write_plan(root):
    modules = {}
    for name, text in FIXTURES.items():
        source = root / replay.module_path(name, ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(text.encode("utf8"))
        modules[name] = (root, source, replay.sha_file(source), replay.imports(text, source))
    return SimpleNamespace(local=modules, order=list(modules), remote=set())


def build(lean, objects, plan, warm):
    objects.mkdir()
    identity = {"source_manifest": replay.sha_file(replay.HERE / "MODULES.tsv"),
                "external": "local-test-fixture"}
    (objects / "environment.json").write_text(json.dumps(identity), encoding="utf8")
    replay.run_plan(plan, lean, [], objects, identity, False, 1, 0, False, warm)
    with patch.object(replay, "Closure", return_value=plan):
        _, _, stamps = check_receipts.verify(objects)
    for name in plan.order:
        stamp = stamps[name]
        expected = set(replay.PARTS) if name != "Plain" else {".olean"}
        assert set(stamp["artifacts"]) == expected, stamp
        assert ("worker_sha256" in stamp) == warm, stamp
    print("PASS frontend artifact set" if warm else "PASS command-line artifact set", flush=True)


def worker_negative(lean, scratch, objects, source, root, name, deps, diagnostic):
    env = dict(os.environ, LEAN_PATH=str(objects), LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="1")
    destination = scratch / "rejected.olean"
    log = scratch / "worker.log"
    checker = replay.HERE / "ReplayWorker.lean"
    worker = Worker([str(lean), *replay.STRICT, "--run", str(checker)], scratch, env)
    try:
        with log.open("wb") as out:
            status, _ = worker.run(name, root, source, destination, deps, out,
                                   60, 2048, replay.process_rss_kib)
    finally:
        worker.close()
    assert status == "FAIL" and diagnostic in log.read_text(encoding="utf8"), log.read_bytes()
    assert not any(destination.with_suffix(ext).exists() for ext in replay.PARTS)
    print(f"PASS frontend rejects {diagnostic}", flush=True)


def receipt_negatives(objects, plan):
    base = objects / "Leaf.olean"
    with patch.object(replay, "Closure", return_value=plan):
        _, _, stamps = check_receipts.verify(objects)
        require_complete(plan, stamps, objects)
        path = base.with_suffix(".ir")
        saved = path.read_bytes()
        try:
            path.write_bytes(saved + b"test mutation")
            rejected("changed IR receipt", "invalid receipt", lambda: check_receipts.verify(objects))
        finally:
            path.write_bytes(saved)
        path = base.with_suffix(".olean.private")
        missing = path.with_suffix(".private.saved")
        path.rename(missing)
        try:
            rejected("missing private part", "incomplete compiler artifact set",
                     lambda: check_receipts.verify(objects))
        finally:
            missing.rename(path)
        orphan = objects / "Unreceipted.ir.sig"
        orphan.write_bytes(b"unreceipted")
        try:
            rejected("unreceipted IR signature", "unreceipted object",
                     lambda: require_complete(plan, stamps, objects))
        finally:
            orphan.unlink()


def kernel_checks(lean, scratch, plan, objects):
    checker = replay.HERE / "KernelReplay.lean"
    entries = [check_kernel.object_entry(name, objects, plan.local[name][1], plan.local[name][3])
               for name in plan.order]
    kernel_plan = scratch / "kernel-plan.json"

    def run(entries):
        kernel_plan.write_text(json.dumps({"publicImports": ["Init"], "localObjects": entries}),
                               encoding="utf8")
        return check_kernel.run_checker(lean, [], kernel_plan, checker, len(entries))

    modules, safe, skipped, duplicates, _ = run(entries)
    assert modules == len(entries) and safe >= 6 and skipped == 1 and duplicates == 1
    print("PASS kernel replay includes private declarations and duplicate proofs", flush=True)
    wrong = scratch / "WrongHeader.lean"
    wrong.write_text(FIXTURES["Sample.Bridge"].replace("public import", "import"), encoding="utf8")
    wrong_entry = {**entries[1], "sourcePath": str(wrong)}
    rejected("kernel rejects changed import visibility", "Object imports differ",
             lambda: run([entries[0], wrong_entry, *entries[2:]]))

    compiler = scratch / "Corrupt.lean"
    compiler.write_bytes(CORRUPT.encode("utf8"))
    wrong_dir = scratch / "corrupt"
    wrong_dir.mkdir()
    original = objects / "DuplicatesB.olean"
    invalid = wrong_dir / original.name
    run_lean(lean, [], ["--run", str(compiler), str(original), str(invalid)])
    for ext in (".ir.sig", ".ir"):
        shutil.copyfile(original.with_suffix(ext), invalid.with_suffix(ext))
    wrong_entry = check_kernel.object_entry("DuplicatesB", wrong_dir, plan.local["DuplicatesB"][1], [])
    rejected("kernel rejects an invalid repeated proof", "Kernel rejected duplicate proof",
             lambda: run([*entries[:-1], wrong_entry]))


def main():
    lean = Path(subprocess.check_output(["elan", "which", "lean"], text=True).strip())
    version = subprocess.check_output([str(lean), "--version"], text=True)
    if "4.37.1" not in version or "6be762c4573d467cf3159beda61a8e74cc269a36" not in version:
        raise RuntimeError(f"expected pinned Lean 4.37.1, got {version.strip()}")
    cache = replay.HERE.parents[2] / ".lake"
    cache.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="continuation-micro-", dir=cache) as directory:
        scratch = Path(directory)
        root = scratch / "sources"
        plan = write_plan(root)
        objects = scratch / "worker"
        build(lean, scratch / "cold", plan, False)
        build(lean, objects, plan, True)
        worker_negative(lean, scratch, objects, plan.local["Sample.Bridge"][1], root,
                        "Sample.Bridge", ["Wrong"], "unexpected imports")
        warning = scratch / "Warning.lean"
        warning.write_bytes(b"module\npublic theorem Warning.proof : True := by sorry\n")
        worker_negative(lean, scratch, objects, warning, scratch,
                        "Warning", [], "declaration uses `sorry`")
        receipt_negatives(objects, plan)
        kernel_checks(lean, scratch, plan, objects)


if __name__ == "__main__":
    main()

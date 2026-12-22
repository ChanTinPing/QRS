#!/usr/bin/env python3
"""Run python3 proofs/test_spin_glass_replay.py with Lean 4.37.1. No Mathlib or Git needed."""
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace


# Execute the sibling file without importing it into a source-tree __pycache__.
verify = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("verify.py"))))
SOURCES = {
    "LeafA": "def Sample.seed : Nat := 7\ntheorem Sample.one : True := True.intro\n",
    "LeafB": "theorem Sample.β : True := True.intro\n",
    "SpinGlass": "import LeafA\nimport LeafB\ntheorem Sample.goal : True := Sample.one\n",
}


def compile_module(directory, name, text, *extra):
    (directory / f"{name}.lean").write_bytes(text.encode("utf-8"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (directory, *extra))))
    subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                   cwd=directory, env=env, check=True)


def exercise(temp):
    driver = verify.Snapshot(False).read(*verify.SPIN_REPLAY)
    base, external = temp / "base", temp / "external"
    base.mkdir()
    external.mkdir()
    for name, text in SOURCES.items():
        compile_module(base, name, text)
    audit = verify.SPIN_AUDIT.replace("EXTRA_MODULES", "`LeafA, `LeafB, `SpinGlass")
    compile_module(base, "AuditRelease", "import SpinGlass\nimport Lean\n" +
                   audit.replace("SPIN_ENDPOINTS", "`Sample.goal"))

    def fixture(label):
        return shutil.copytree(base, temp / label)

    def replay(build, reason=None):
        log = StringIO()
        try:
            with redirect_stdout(log):
                verify.replay_spin_glass(build, driver, [build, external], len(SOURCES), ["Sample.goal"])
        except (ValueError, subprocess.CalledProcessError) as exc:
            if not reason or reason not in str(exc) + log.getvalue():
                raise RuntimeError(f"{build.name}: unexpected failure\n{log.getvalue()}") from exc
        else:
            if reason:
                raise RuntimeError(f"{build.name}: accepted, expected rejection for {reason}")
        print(f"PASS {build.name}", flush=True)

    replay(fixture("clean"))
    moduled = temp / "module visibility"
    moduled.mkdir()
    for name, text in SOURCES.items():
        if name == "LeafA":
            text = ("private def Sample.secret : Nat := 7\n"
                    "public def Sample.seed : Nat := Sample.secret\n"
                    "public theorem Sample.one : True := True.intro\n")
        else:
            text = text.replace("import ", "public import ").replace("theorem ", "public theorem ")
        compile_module(moduled, name, "module\n" + text)
    compile_module(moduled, "AuditRelease", "import SpinGlass\nimport Lean\n" +
                   audit.replace("SPIN_ENDPOINTS", "`Sample.goal"))
    if "Sample.secret" not in (moduled / "AuditNames.tsv").read_text(encoding="utf-8"):
        raise RuntimeError("Import audit did not inspect the private module declaration")
    replay(moduled)
    rows = (base / "AuditNames.tsv").read_text(encoding="utf-8").splitlines()
    # Swapping kinds preserves the number of theorems and declarations.
    swap = {"T\tSample.one": "C\tSample.one", "C\tSample.seed": "T\tSample.seed"}
    for label, changed in {
        "renamed": [r.replace("Sample.one", "Sample.other") for r in rows],
        "swapped kinds": [swap.get(r, r) for r in rows],
        "missing row": [r for r in rows if r != "T\tSample.β"],
    }.items():
        build = fixture(label)
        (build / "AuditNames.tsv").write_bytes(("\n".join(changed) + "\n").encode("utf-8"))
        replay(build, "disagree on declaration names or kinds")

    # Replace a sibling after the audit. The same name and type now have a different proof.
    build = fixture("different proof")
    compile_module(build, "LeafB", SOURCES["LeafB"] + "theorem Sample.one : True := Sample.β\n")
    replay(build, "different proof from LeafA: Sample.one")

    # Even a byte-identical local module must stay out of the external base.
    shutil.copyfile(base / "LeafA.olean", external / "LeafA.olean")
    compile_module(external, "Bridge", "import LeafA\n")
    build = fixture("external shadow")
    compile_module(build, "SpinGlass", "import Bridge\n" + SOURCES["SpinGlass"], external)
    replay(build, "local module in external base: LeafA")


if __name__ == "__main__":
    cache = verify.ROOT / ".lake"
    cache.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="spin-micro-", dir=cache) as tmp:
        exercise(Path(tmp))

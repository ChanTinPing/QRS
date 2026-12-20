#!/usr/bin/env python3
"""Replay the pinned QRS theory closure in an empty Lean object directory.

Run from the Lake project whose Response/ directory contains the sources:
    lake update
    lake exe cache get
    lake env python3 proofs/qrs-4.37.1/replay.py --project . -j 2
Keep AuditTheory.lean and QRS-THEORY-SOURCES-AND-OBJECTS.tsv next to this script.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
LEAN_COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
LOCK_SHA256 = "5ea180a170b835764783a8132168cc17663221bd35ca24e2ea9f56d1e65e3db2"
AUDIT_SHA256 = "abcf4941d981117367d7c7ac385dc0e3db8cc3e8e75e10a24996c8e17f00ae41"
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+"
    r"(?:all[ \t]+)?(Response[.A-Za-z0-9_']*)[ \t]*(?:--[^\n]*)?$",
    re.MULTILINE,
)
LEAN_PATH_RE = re.compile(r"Response(?:/[A-Za-z0-9_']+)*\.lean")

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read_plan(project, lock):
    if sha256(lock) != LOCK_SHA256:
        raise ValueError("QRS source lock digest differs from the verified receipt")
    source_paths, imports = {}, {}
    with lock.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            rel = row["source_path"]
            if not LEAN_PATH_RE.fullmatch(rel):
                raise ValueError(f"Invalid project-relative source name: {rel}")
            path = project / rel
            if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(project):
                raise ValueError(f"Missing or external source: {rel}")
            raw = path.read_bytes()
            git_blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
            if git_blob != row["git_blob"] or hashlib.sha256(raw).hexdigest() != row["source_sha256"]:
                raise ValueError(f"Source bytes differ from the verified receipt: {rel}")
            name = ".".join(Path(rel).with_suffix("").parts)
            if name in source_paths:
                raise ValueError(f"Duplicate source: {rel}")
            source_paths[name] = path
            imports[name] = set(IMPORT.findall(raw.decode()))
    qrs = {n for n in source_paths if n == "Response.QRS" or n.startswith("Response.QRS.")}
    on_disk = {"Response.QRS"} | {
        ".".join(f.relative_to(project).with_suffix("").parts)
        for f in (project / "Response/QRS").rglob("*.lean")
    }
    if len(source_paths) != 80 or len(qrs) != 74 or qrs != on_disk:
        raise ValueError("QRS theory source scope differs from the 74 + 6 recorded modules")
    reachable = set()
    pending = list(qrs)
    while pending:
        target = pending.pop()
        if target in reachable:
            continue
        if target not in imports:
            raise ValueError(f"Missing local import {target}")
        reachable.add(target)
        pending.extend(imports[target])
    if reachable != set(source_paths):
        raise ValueError("Unexpected or unreachable source modules")
    return source_paths, imports

def run_checked(args, cwd, env=None):
    res = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if res.stdout:
        print(res.stdout, end="", flush=True)
    if res.returncode:
        raise SystemExit(res.returncode)
    if "declaration uses `sorry`" in res.stdout or re.search(r"depends on axioms: .*\bsorryAx\b", res.stdout):
        raise SystemExit("Admitted Lean proof found")

def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--project", type=Path, default=Path("."))
    a.add_argument("--packages", type=Path, help="Permit an already prepared, pinned Mathlib package directory")
    scope = a.add_mutually_exclusive_group()
    scope.add_argument("--plan-only", action="store_true")
    scope.add_argument("--check-environment", action="store_true",
                       help="Check source, compiler and dependency pins without compiling")
    a.add_argument("-j", type=int, default=1)
    o = a.parse_args()
    if o.j < 1:
        a.error("Expect positive job count")
    project = o.project.resolve()
    here = Path(__file__).resolve().parent
    lock = here / "QRS-THEORY-SOURCES-AND-OBJECTS.tsv"
    audit = here / "AuditTheory.lean"
    sources, graph = read_plan(project, lock)
    if sha256(audit) != AUDIT_SHA256:
        raise SystemExit("QRS axiom audit source differs from the verified receipt")
    print(f"Verified source-byte lock for {len(graph)} modules (74 QRS + 6 shared).", flush=True)
    if o.plan_only:
        return
    version = subprocess.check_output(["lean", "--version"], cwd=project, text=True).strip()
    if "version 4.37.1," not in version or LEAN_COMMIT not in version:
        raise SystemExit(f"Expected Lean 4.37.1 commit {LEAN_COMMIT}; got {version}")
    packages = (o.packages or project / ".lake/packages").resolve()
    mathlib = packages / "mathlib"
    mathlib_rev = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    if mathlib_rev != MATHLIB:
        raise SystemExit(f"Expected Mathlib {MATHLIB}; got {mathlib_rev}")
    print(version, "Mathlib " + mathlib_rev, sep="\n", flush=True)
    manifest = subprocess.check_output(
        ["git", "-C", str(mathlib), "show", f"{MATHLIB}:lake-manifest.json"], text=True)
    dependencies = json.loads(manifest)["packages"]
    package_libs = [mathlib / ".lake/build/lib/lean"]
    for item in dependencies:
        name, expected = item["name"], item["rev"]
        if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise SystemExit(f"Invalid package name in Mathlib lock: {name!r}")
        dep = packages / name
        if not dep.exists():
            dep = mathlib / ".lake/packages" / name
        rev = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"], text=True).strip()
        if rev != expected:
            raise SystemExit(f"Expected dependency {name} {expected}; got {rev}")
        package_libs.append(dep / ".lake/build/lib/lean")
    print(f"Verified all {len(dependencies)} Mathlib transitive dependency Git revisions.", flush=True)
    if o.check_environment:
        return
    with TemporaryDirectory(prefix="qrs-lean-4371-") as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build] + package_libs)))
        def compile_source(name):
            output = (build / Path(*name.split("."))).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            strict = ["-DwarningAsError=true"] if name == "Response.QRS" or name.startswith("Response.QRS.") else []
            run_checked(["lean", "-j1", *strict, "--root=" + str(project),
                         "-o", str(output), str(sources[name])], cwd=project, env=env)
            print("OK " + name, flush=True)
        done = set()
        with ThreadPoolExecutor(o.j) as pool:
            running = {}
            while len(done) < len(graph):
                for name, imports in graph.items():
                    if len(running) >= o.j:
                        break
                    if name not in done and name not in running.values() and imports <= done:
                        running[pool.submit(compile_source, name)] = name
                if not running:
                    raise RuntimeError("Import cycle in pinned QRS graph")
                completed, _ = wait(running, return_when=FIRST_COMPLETED)
                for f in completed:
                    f.result()
                    done.add(running.pop(f))
        print(f"Compiled {len(done)} modules in an empty object directory.", flush=True)
        run_checked(["lean", "-j1", "-DwarningAsError=true", str(audit)],
                    cwd=project, env=env)

if __name__ == "__main__":
    main()

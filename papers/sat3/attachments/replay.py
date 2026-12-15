#!/usr/bin/env python3
"""Offline, fail-closed replay of the numerical obligations in XXXI with integer/rational calculations, including North IX-XI."""
import argparse
import ast
from hashlib import sha256
import importlib.metadata as meta
import os
from pathlib import Path
import platform
import subprocess
import sys
from time import monotonic

from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent
GROUPS = {"A": "derivative", "P": "sign", "N": "estimates", "S": "planting"}
SHA256 = {
    "A/verify_null.py": "0f703477cddded7dad6153ea2a12028ac1702036db7a292cd260d22b12dbe2c7",
    "N/verify_mixed.py": "487b99318f3d1cf72e9bf743db46c8fcdedd0739802e75bcb48c9b082d5fa73d",
    "N/verify_rows.py": "8f24a873873e7d3d04f39e752263b6f6eae5d50140cdeff582f72dbd64815014",
    "P/verify_moving.py": "ba346f7eb622cda2f16b1dc5ab983a4b89200f25db5b1fd549c906eaf8699b7c",
    "P/verify_null.py": "999e18268397153728cca377b0a28082722bdefc997c07bd7282b7b47265527e",
    "P/verify_poles.py": "001bc4875c7be88149045ffc4c0ab567389ab25ff444ca59c13a69023c1a0759",
    "S/high_witnesses.txt": "b0a526cf99d55f333710ccd8672e83fe36db9f086659abee4fbf9b083050c9a7",
    "S/kappa_caps.json": "568faf2888e3d23c63a910820f73ba99938ad4478fdc0f608afb9a4b214913c3",
    "S/mixed_caps.json": "52c08d95cf316705d6b5cd68babdb2522c636f562a208a68167b59e7d7927ebe",
    "S/verify_integer_arm.py": "0a306a8bdc750a807c31bca4bb4130845911b35af1e3b17c5d1d4bc7af157ed3",
    "S/verify_integer_caps.py": "2ac56855f3216ee86c3a281b74064a068d1db3feff731d853c29b47344c4a411",
    "S/verify_integer_high.py": "4b623a8a48d1acb5b553a463f990dbd599b01929ea22f951be22724fffe293a3",
    "S/verify_integer_matrix.py": "da36f38d855cc6854883b0ed92293d20fe0408660d18b1fdb52452a48b971096",
    "S/verify_integer_orbit.py": "3b3b89d5afa6faaf60b44c0f6cddabe0ca7dbab9bb617fed0fe694dedc003f32",
    "S/verify_null_arm.py": "58b19eac2b55e61c24a7e64a100848eb5b27fe3f4d0c747c768a2fdc7fd16f3c"
}
# Insertion order is the run order. Markers supplement (never replace) exit status.
CORE = {
    "S/verify_integer_orbit.py": "Schur bounds",
    "A/verify_null.py": "after splitting",
    "P/verify_null.py": "j 3 ",
    "S/verify_integer_arm.py": "thinning error upper",
    "N/verify_rows.py": "row   upper",
    "N/verify_mixed.py": "kappa (millionths, upper)",
    "P/verify_moving.py": "tangent ",
    "P/verify_poles.py": "smallest margin",
    "S/verify_integer_caps.py": "19 exact grid caps passed",
}
MATRIX = {"S/verify_integer_high.py": "X: all 18, worst in 1e-12 units"}
# All imports stay in the current directory. One shared kernel for IX and X.
BOOT = """import sys, runpy
from pathlib import Path
file = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(file.parent))
sys.argv = [str(file)] + sys.argv[2:]
runpy.run_path(str(file), run_name='__main__')
"""

def require(ok, why):
    if not ok:
        raise SystemExit("FAIL: " + why)

def literal(path, name):
    for n in ast.parse((ROOT / path).read_text(encoding='utf-8')).body:
        if (isinstance(n, ast.Assign) and len(n.targets) == 1 and
            isinstance(n.targets[0], ast.Name) and n.targets[0].id == name):
            return [tuple(r) for r in ast.literal_eval(n.value)]
    raise SystemExit("Missing literal " + path + " " + name)

def preflight():
    require(__debug__ and sys.flags.isolated and sys.dont_write_bytecode,
            "use python3 -I -B replay.py (no -O)")
    require(set(CORE) | set(MATRIX) | {"S/verify_integer_matrix.py","S/verify_null_arm.py"} == {x for x in SHA256 if x.endswith(".py")},
            "inventory and execution list disagree")
    for group in "SNPA":
        d = ROOT / group
        require(d.is_dir() and not d.is_symlink(), "expected folder " + group)
        # Reject surprise bytecode, packages, extensions or extra untracked files.
        names = {group + "/" + p.name for p in d.iterdir()}
        require(names == {x for x in SHA256 if x.startswith(group + "/")},
                "unexpected or missing files in " + group + " (use a clean copy)")
    for f, expected in SHA256.items():
        p = ROOT / f
        require(p.is_file() and not p.is_symlink(), "expected file " + f)
        require(sha256(p.read_bytes()).hexdigest() == expected, "SHA-256 " + f)
    orig = "S/verify_null_arm.py"
    raw = literal(orig, "raw")
    require(len(raw) == 72 and len(set(k for k,_,_ in raw)) == 72, "prior indices")
    for f,n,k in [("A/verify_null.py","raw",72),("P/verify_null.py","raw",72),
                  ("N/verify_rows.py","RAW",18),("P/verify_moving.py","raw",36),
                  ("P/verify_poles.py","raw",72)]:
        require(literal(f,n) == raw[:k], "prior table mismatch: " + f)
    arm = literal(orig,"armraw")
    require(len(arm)==62 and arm == literal("P/verify_poles.py","armraw"),
            "arm table mismatch")
    print("Hashes OK:", len(SHA256), "files. Prior copies and 62-atom arm agree.", flush=True)
    return raw

def runtime(mode):
    for var in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS",
                "NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"):
        os.environ[var] = "1"
    versions = {"numpy":"2.3.5"}
    os.environ["SAT3_FAST"] = "0"
    print(platform.python_implementation(),sys.version.split()[0],
          platform.system(),platform.machine(),flush=True)
    for key, expected in versions.items():
        v = meta.version(key)
        print(key, v, flush=True)
        if mode == "full":
            require(v == expected, "this replay pins " + key + "==" + expected)
    import numpy as np
    require(np.iinfo(np.int64).max == 2**63-1, "signed int64 required")
    require(np.dtype(int).itemsize == 8 and (np.int64(-3) >> 1) == -2,
            "requires 64-bit default integer and arithmetic right shifts")
    print("Signed integer kernel forced; SAT3_FAST=0", flush=True)

def run(path, marker, prior):
    print("\n>>>",path,flush=True)
    start = monotonic()
    args = [sys.executable,"-I","-B","-u","-c",BOOT,str(ROOT/path)]
    if path in MATRIX:
        args.append("--all")
    with subprocess.Popen(args, cwd=ROOT, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8") as child:
        lines = []
        for line in child.stdout:
            print(line, end="", flush=True)
            lines.append(line)
        status = child.wait()
    require(status == 0, path + " returned " + str(status))
    require(any(line.startswith(marker) for line in lines), "missing endpoint: " + path)
    if path in MATRIX:
        require(any(s.startswith("IX: all 23,") for s in lines) and
                [int(s.split()[1]) for s in lines if s.startswith("high ")] == list(range(393,411)),
                "did not observe all IX/X boxes")
    if path == "S/verify_integer_orbit.py":
        tables = [ast.literal_eval(line) for line in lines if line.startswith("[(")]
        require(len(tables)==1 and len(tables[0])==len(prior), "selected-law output format")
        for x, (j,lo,hi) in zip(tables[0],prior):
            k,a,b = x
            require(k==j and lo<=a<=b<=hi, "uncovered moment of order " + str(k))
        print("All 72 freshly enclosed moments fit the downstream tables.", flush=True)
    print("OK",path,"%.2fs"%(monotonic()-start),flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=("full","hashes","caps","core","matrix"), default="full",
                        help="Only full replays every numerical step.")
    mode = parser.parse_args().phase
    prior = preflight()
    if mode == "hashes":
        print("Inventory only; no numerical checks run.")
        return
    runtime(mode)
    tasks = dict(CORE)
    if mode == "full":
        tasks.update(MATRIX)
    elif mode == "matrix":
        tasks = dict(MATRIX)
    elif mode == "caps":
        tasks = {k:v for k,v in CORE.items() if k.endswith("/verify_integer_caps.py")}
    t = monotonic()
    for path, marker in tasks.items():
        run(path, marker, prior)
    print("\nPASS phase=%s scripts=%d elapsed=%.2fs"%(mode,len(tasks),monotonic()-t))
    if mode != "full":
        print("PARTIAL RUN: not the entire numerical chain.")

if __name__ == "__main__":
    # Stage only declared inputs. Other experiments in the same source
    # folders must never participate in local imports.
    with TemporaryDirectory(prefix="sat3-") as scratch:
        ROOT = Path(scratch)
        for group, folder in GROUPS.items():
            require(not (SOURCE / folder).is_symlink(), "unexpected link " + folder)
            (ROOT / group).mkdir()
        for rel, digest in SHA256.items():
            group, name = rel.split("/")
            source = SOURCE / GROUPS[group] / name
            require(source.is_file() and not source.is_symlink(), "missing file " + rel)
            payload = source.read_bytes()
            require(sha256(payload).hexdigest() == digest, "SHA-256 " + rel)
            (ROOT / rel).write_bytes(payload)
        main()

#!/usr/bin/env python3
"""Prepare the omitted SAT certificate source files without Git or Lean."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
INPUT = HERE / "inputs"
MATRIX_SHA = "a3d69e5f705df0567a74eef2c18def71fbbfeb8ff1ae3d605fafdfdbc19bcf42"
MATRIX_JSON_SHA = "d3ca930debcbc1c75f005895ae11bd94f49bad02716b31da887331c2eb427ead"


def run(file, args=(), *, cwd):
    subprocess.run([sys.executable, "-X", "utf8", "-B", str(file), *map(str,args)],
                   cwd=cwd, check=True)


def matrix_payload(dest):
    dest.mkdir()
    paths = sorted((INPUT / "matrix" / "matrix.npy.gz.parts").glob("part-*"))
    if len(paths) != 30 or [p.name for p in paths] != [f"part-{i:02}" for i in range(30)]:
        raise SystemExit("missing or unexpected fixed matrix piece")
    dig = hashlib.sha256()
    with (dest / "matrix.npy.gz").open("xb") as out:
        for i,p in enumerate(paths):
            if p.is_symlink() or p.stat().st_size != (614400 if i<29 else 137587):
                raise SystemExit("unexpected matrix piece: " + p.name)
            raw = p.read_bytes()
            dig.update(raw)
            out.write(raw)
    if dig.hexdigest() != MATRIX_SHA:
        raise SystemExit("compressed matrix hash mismatch")
    data = (INPUT / "matrix" / "input.json").read_bytes()
    if hashlib.sha256(data).hexdigest() != MATRIX_JSON_SHA:
        raise SystemExit("matrix metadata hash mismatch")
    (dest / "input.json").write_bytes(data)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def copy_expected(work, files, dst):
    for name,expected in files:
        path = Path(*name.split(".")).with_suffix(".lean")
        available = (work / path).read_bytes()
        # Some legacy generation scripts differ only by the final newline.
        # A byte variant is accepted only if it is the independently frozen blob.
        lf = available.replace(b"\r\n", b"\n")
        candidates = [available, lf, *(lf.rstrip(b"\n")+b"\n"*n for n in range(4))]
        match = next((v for v in candidates if blob(v) == expected),None)
        if match is None:
            raise SystemExit("generated source hash mismatch: " + name)
        out = dst / path
        out.parent.mkdir(parents=True,exist_ok=True)
        with out.open("xb") as f:
            f.write(match)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("generated",type=Path,help="new directory outside the checkout")
    ns = a.parse_args()
    out = ns.generated.resolve()
    if out.exists() or ns.generated.is_symlink() or out.is_relative_to(HERE.parents[1]) or not out.parent.is_dir():
        raise SystemExit("use a new path outside the Lean project, with an existing parent")
    need={}
    for row in (HERE/"SOURCE-ROOTS.tsv").read_text(encoding="utf-8").splitlines():
        if row and not row.startswith("#"):
            m,k = row.split("\t")
            if k == "generated":
                need[m]=None
    lanes={}
    for index in sorted(HERE.glob("closure-*.tsv")):
        for row in index.read_text(encoding="utf-8").splitlines():
            if row and not row.startswith("#"):
                m,h,l,_ = row.split("\t")
                if m in need:
                    if need[m] is not None:
                        raise SystemExit("duplicate generated module: " + m)
                    need[m] = l
                    lanes.setdefault(l,[]).append((m,h))
    if set(lanes) != {"H","N","D","B","F"} or None in need.values():
        raise SystemExit("unexpected generation lanes")
    with tempfile.TemporaryDirectory(prefix="sat3-sources-",dir=out.parent) as td:
        common = Path(td)
        staged = common/"staged"
        staged.mkdir()
        for l in ("H","N","D","B","F"):
            work=common/"work"
            work.mkdir()
            if l=="H":
                run(INPUT/"base"/"extract154.py",["--stage",work],cwd=work)
            elif l=="N":
                run(INPUT/"scalar"/"offline47.py",[work],cwd=work)
            elif l=="D":
                run(INPUT/"tagged"/"tagged_generate.py",["0","1","4","5","6"],cwd=work)
            elif l=="B":
                arms=HERE/"SATDotNorthArms.lean"
                if not arms.is_file():
                    arms=staged/"SATDotNorthArms.lean"
                run(INPUT/"middle"/"regenerate_middle.py",[arms,work],cwd=work)
            else:
                matrix=common/"matrix"
                matrix_payload(matrix)
                run(HERE/"prepare_north.py",
                    [work,INPUT/"packed",matrix,INPUT/"middle"/"chord",
                     INPUT/"middle",INPUT/"arm-oracle"],cwd=work)
                shutil.rmtree(matrix)
            copy_expected(work,lanes[l],staged)
            shutil.rmtree(work)
        staged.rename(out)
    print(f"Prepared {len(need)} exact Lean sources; Lean was not invoked.")


if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Prepare the omitted SAT certificate source files without Git or Lean."""
import argparse
import hashlib
from pathlib import Path
import re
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


def generated_ports(path):
    ports = {}
    for row in path.read_text(encoding="utf-8").splitlines():
        if not row or row.startswith("#"):
            continue
        name, original, mode, old, new, count = row.split("\t")
        if (
            not re.fullmatch(r"[0-9a-f]{40}", original)
            or not re.fullmatch(r"[A-Za-z0-9_.]+", name)
            or mode not in {"identifier", "line"}
            or not count.isdecimal() or int(count) < 1
            or not old or old == new
        ):
            raise SystemExit("invalid generated-source port row: " + name)
        if mode == "identifier" and any(
            not re.fullmatch(r"[A-Za-z0-9_.]+", identifier) for identifier in (old, new)
        ):
            raise SystemExit("invalid generated-source identifier port: " + name)
        entry = ports.setdefault(name, (original, []))
        if entry[0] != original or any((kind, before) == (mode, old) for kind, before, _, _ in entry[1]):
            raise SystemExit("inconsistent generated-source port row: " + name)
        entry[1].append((mode, old, new, int(count)))
    return ports


def port_source(name, raw, port):
    if port is None:
        return raw
    original, edits = port
    if blob(raw) != original:
        raise SystemExit("original generated source hash mismatch: " + name)
    for mode, before, after, count in edits:
        if mode == "identifier":
            pattern = re.compile(
                rb"(?<![\w\x80-\xff'])" + re.escape(before.encode()) + rb"(?![\w\x80-\xff'])"
            )
            replacement = after.encode()
        else:
            pattern = re.compile(rb"^" + re.escape(before.encode()) + rb"(?:\n|$)", re.MULTILINE)
            replacement = after.encode() + b"\n" if after else b""
        raw, actual = pattern.subn(lambda _: replacement, raw)
        if actual != count:
            raise SystemExit("wrong generated-source port count: " + name)
    return raw


def copy_expected(work, files, dst, ports):
    for name,expected in files:
        path = Path(*name.split(".")).with_suffix(".lean")
        available = (work / path).read_bytes()
        # Some legacy generation scripts differ only by the final newline.
        # A byte variant is accepted only if it is the independently frozen blob.
        lf = available.replace(b"\r\n", b"\n")
        candidates = [available, lf, *(lf.rstrip(b"\n")+b"\n"*n for n in range(4))]
        port = ports.get(name)
        original = port[0] if port else expected
        match = next((v for v in candidates if blob(v) == original),None)
        if match is None:
            raise SystemExit("original generated source hash mismatch: " + name)
        match = port_source(name, match, port)
        if blob(match) != expected:
            raise SystemExit("ported generated source hash mismatch: " + name)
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
    # Pre-encoding sources and the final module closure have separate pins.
    for row in (HERE/"generated-sources.tsv").read_text(encoding="utf-8").splitlines():
        if row and not row.startswith("#"):
            m,h,l = row.split("\t")
            if m not in need or need[m] is not None:
                raise SystemExit("duplicate or unexpected generated module: " + m)
            need[m] = l
            lanes.setdefault(l,[]).append((m,h))
    ports = generated_ports(HERE/"generated-port.tsv")
    if not ports.keys() <= need.keys():
        raise SystemExit("port contains a nongenerated source")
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
            copy_expected(work,lanes[l],staged,ports)
            shutil.rmtree(work)
        staged.rename(out)
    print(f"Prepared {len(need)} exact Lean sources; Lean was not invoked.")


if __name__=="__main__":
    main()

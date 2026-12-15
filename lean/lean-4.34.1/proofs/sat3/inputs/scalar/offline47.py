#!/usr/bin/env python3
"""python3 offline47.py NEW_OR_COMPATIBLE_FLAT_ROOT

Regenerate all North scalar and negative-tail inputs offline.
Use this directory (scalar/) intact with its offline/ folder. This is
source generation, not a Lean replay. Also installs NorthRayData.lean
if it is absent; the matrix proof and dependencies are separate.
"""
from pathlib import Path
import sys
import tempfile
import ea47

here=Path(__file__).resolve().parent
src=here/"offline"

def main(dst):
    with tempfile.TemporaryDirectory(prefix="ray47-") as td:
        root=Path(td)
        sat=root/"research/release-lean/sat"
        sub=sat/"middle-rays/scalar"
        sub.mkdir(parents=True)
        (sat/"m30-lite").mkdir()
        for script,h in ea47.SCRIPTS.items():
            (sub/script).write_bytes(ea47.checked(here/script,h))
        with (src/"static.lean.txt").open("rb") as f:
            for n,h,group in ea47.records():
                if group=="generated":
                    continue
                sizes=f.readline().decode().split()
                if len(sizes)!=5 or sizes[:4]!=["--","SOURCE",n,h]:
                    raise SystemExit("unexpected source header: "+n)
                path=sat/group/(n+".lean")
                path.write_bytes(f.read(int(sizes[-1])))
                ea47.checked(path,h)
                if f.read(1)!=b'\n':
                    raise SystemExit("bad source separator")
            if f.read(1):
                raise SystemExit("extra source data")
        ray=root/"NorthRayData.lean"
        with ray.open("wb") as f:
            for i in range(8):
                f.write((src/f"NorthRayData-{i}.lean.txt").read_bytes())
        data=ea47.checked(ray,ea47.RAY)
        raw=src/"literals.txt"
        out=dst/ray.name
        if out.exists():
            ea47.checked(out,ea47.RAY)
        ea47.stage(root,dst,ray,raw,raw)
        if not out.exists():
            with out.open("xb") as f:
                f.write(data)
        ea47.checked(out,ea47.RAY)
        print("Packed matrix-column witnesses checked; no Lean compilation.")

if __name__=="__main__":
    main(Path(sys.argv[1]).resolve())

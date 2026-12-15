#!/usr/bin/env python3
"""Check or materialize the 154 shared inputs to the middle-window proof.

  python3 extract154.py                    # verify all raw text records
  python3 extract154.py --stage FLAT_ROOT  # create missing .lean files
  python3 extract154.py --check FLAT_ROOT  # check installed .lean files only

The archive uses uncompressed UTF-8 with LF endings. A header and explicit
byte count preserve the source's exact trailing whitespace. No git metadata,
external programs, Python packages, Lean binaries or network access needed.
This is a source replay only. It never executes code from an archive.
"""
import argparse
from collections import Counter
from hashlib import sha1
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SIZES = {"m30-check":78, "SATSign":7, "rendered":60, "reduced-draft":9}
EXT = set("""Response.SAT.Arm Response.SAT.Batch Response.SAT.Branch
    Response.SAT.Inverse Response.SAT.Op Response.SATModel.Boundary
    Response.SATModel.Orbit Response.SATModel.PriorCap Response.SATSign.GridCore
    Response.SATSign.Interval Response.SATSign.MeshBase Response.SATSign.PriorPowers""".split())
READ = re.compile(rb"(?m)^ *(?:(?:public|meta|private) +)*import +(?:all +)?([A-Za-z0-9_.]+)")
LIB = {"Mathlib","Lean","Std","Init","Batteries","Aesop"}

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def blob(b):
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def records():
    lines=(HERE/"ORDER.tsv").read_text("utf-8").splitlines()[1:]
    result=[]
    for s in lines:
        name,h,kind,part,size=s.split("\t")
        require(re.fullmatch(r"SATDot[A-Za-z0-9_]+|Response\.SATSign\.[A-Za-z0-9_]+",name),name)
        require(re.fullmatch(r"[0-9a-f]{40}",h),name)
        require(1<=int(part)<=8 and int(size)>0,name)
        result.append((name,h,kind,int(part),int(size)))
    require(len({r[0] for r in result})==154 and Counter(r[2] for r in result)==SIZES, "wrong module list")
    return result

def rel(n):
    return Path(*n.split(".")).with_suffix(".lean")

def archive():
    m={}
    rows=records()
    for i in range(1,9):
        path=HERE/f"sources-{i:02}.lean.txt"
        with path.open('rb') as f:
            for n,h,k,j,size in rows:
                if i!=j:
                    continue
                require(f.readline()==f"-- SOURCE {n} {h} {size}\n".encode(), f"header mismatch: {n}")
                b=f.read(size)
                require(blob(b)==h and f.read(1)==b'\n', f"blob mismatch: {n}")
                m[n]=b
            require(not f.read(1),"unread bytes in "+str(path))
    return m

def check(files):
    seen=set()
    outside=set()
    for n,h,kind,i,size in records():
        b=files[n]
        require(len(b)==size and blob(b)==h,"source mismatch: "+n)
        for raw in READ.findall(b):
            dep=raw.decode()
            if dep.split('.')[0] in LIB:
                continue
            require(dep in seen or dep in EXT,f"{n}: unresolved dependency {dep}")
            if dep in EXT:
                outside.add(dep)
        seen.add(n)
    require(outside==EXT, "wrong set of external proof inputs")
    print("154 source blobs verified, 12 external project imports. No Lean compilation.")

def main():
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument("--stage", type=Path)
    mode.add_argument("--check", type=Path)
    args=p.parse_args()
    if args.check is not None:
        check({n:(args.check/rel(n)).read_bytes() for n,*_ in records()})
        return
    m=archive()
    check(m)
    if args.stage is None:
        return
    pending={}
    for n,b in m.items():
        dst=args.stage/rel(n)
        if dst.exists():
            require(dst.read_bytes()==b,"refusing to overwrite another version: "+str(dst))
        else:
            pending[dst]=b
    for dst,b in pending.items():
        dst.parent.mkdir(exist_ok=True, parents=True)
        with dst.open("xb") as f:
            f.write(b)
    print(f"Created {len(pending)} files, kept {len(m)-len(pending)} identical files.")
    check({n:(args.stage/rel(n)).read_bytes() for n in m})

if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Source-only North certificate generation for a new flat export.

No Lean/receipt use. Entry relies on the pinned packed scripts, .361 matrix,
eight chord witnesses and B's pure-integer moment script/62-arm input.
Prepends no private history or global build configuration.
"""
import argparse
from hashlib import sha1
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def run(file, args=(), *, out):
    subprocess.run([sys.executable,"-B",str(file),*map(str,args)],
                   cwd=out,check=True,env=dict(os.environ,OPENBLAS_NUM_THREADS="1"))

def grouped_source(out, start=32):
    original=(out/"NorthAllProducts.lean").read_text().splitlines()
    names=[f"NorthBlock{i}" for i in range(start)]
    for g in range(start,78,4):
        wave=[(out/f"NorthBlock{i}.lean").read_text().splitlines()
              for i in range(g,min(78,g+4))]
        assert all(w[0]=="import NorthRayData" for w in wave)
        name=f"NorthWave{g}"
        (out/(name+".lean")).write_text(
            "\n".join(["import NorthRayData",*(s for w in wave for s in w[1:])])+"\n")
        names.append(name)
    (out/"NorthAllProducts.lean").write_text(
        "\n".join(["import "+n for n in names]+[s for s in original if not s.startswith("import North")])+"\n")

def fit(file, expected):
    b=file.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==expected

def restore_lf(path):
    # The pinned generators use write_text, which emits CRLF on Windows.
    # Only normalize temporary outputs. Receipts and source pins stay exact.
    if os.linesep == "\r\n":
        raw=path.read_bytes()
        if b"\r\n" in raw:
            path.write_bytes(raw.replace(b"\r\n",b"\n"))

def stage_template(src, dst):
    # The receipt pins the pre-module template. Reverse just the header in
    # the temporary file and subject it to the same exact Git blob check.
    source = src.read_bytes()
    if src.name == "NorthBytes.lean":
        # The legacy elaborator needs public meta declarations in Lean 4.37.
        old = b"public meta import Lean.Elab.Term\npublic meta section\n"
        if source.count(old) != 1:
            raise SystemExit("unexpected packed template header: " + src.name)
        source = source.replace(old, b"@[expose] public section\n", 1)
    header, body = source.split(b"@[expose] public section\n", 1)
    if not header.startswith(b"module\n\npublic import "):
        raise SystemExit("unexpected packed template header: " + src.name)
    dst.write_bytes(header.removeprefix(b"module\n\n").replace(b"public import ", b"import ") + body)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("source","packed","matrix","chords","middle","arms_root"):
        p.add_argument(f,type=Path)
    p.add_argument("--pins",type=Path,default=Path(__file__).with_name("numeric-F.tsv"))
    a=p.parse_args()
    src,pak,matrix,chords,mid,arms = [p.resolve() for p in
        (a.source,a.packed,a.matrix,a.chords,a.middle,a.arms_root)]
    scripts={"produce.py":"d3f1ac9fbedccd1624d65d8731180a1246db80bd","gen_transpose.py":"d9a964253455775d9bc7661f2d1a3c93378ada95","join_sym.py":"7fd9dc7336992ef6c8584f0132470bdfca3e0db5","group_moments.py":"f4f0c9fbde480bc53890d26812524a5bafc94f70","zfast.py":"885cb354a69abb17ee1f09f497a61ff0656d596a","lower.py":"910c5dc2d35897e425ea8dbfac8a30688bd555d9"}
    for name,h in scripts.items():
        if not fit(pak/name,h):
            raise SystemExit("unexpected packed generator: "+name)
    moment=mid/"make_moments_all.py"
    if not any(fit(moment,h) for h in ("9382b6ed2aaf3f6f559195381e0bea575e152073","878bab248ebda1f1744bcc94aa068ff0fdd135b9")):
        raise SystemExit("unexpected moment generator")
    if not src.is_dir(): raise SystemExit("create the target flat source directory first")
    files={}
    for line in a.pins.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        n,h,_=line.split("\t")
        if Path(n).name!=n or n.endswith(".lean"):
            raise SystemExit("bad module name "+n)
        files[n]=h
    if len(files)!=157:
        raise SystemExit("expected 157 final North sources")
    if all((src/(n+".lean")).is_file() and fit(src/(n+".lean"),h) for n,h in files.items()):
        print("Already complete: 157 exact North sources. No Lean run.")
        return
    if any(p.is_symlink() or p.name==".git" or p.suffix in {".olean",".ilean"} for p in src.rglob("*")):
        raise SystemExit("refusing nonportable or non-source target")
    with tempfile.TemporaryDirectory(prefix="north-src-",dir=src.parent) as tmp:
        work=Path(tmp)
        run(pak/"produce.py",(matrix,chords),out=work)
        restore_lf(work/"CHORD-SOURCES.json")
        if (work/"CHORD-SOURCES.json").read_bytes()!=(pak/"CHORD-SOURCES.json").read_bytes():
            raise SystemExit("matrix/rays hash receipt mismatch")
        grouped_source(work)
        run(pak/"gen_transpose.py",out=work)
        run(pak/"join_sym.py",out=work)
        with tempfile.TemporaryDirectory(prefix="raymom-",dir=tmp) as m:
            run(mid/"make_moments_all.py",(arms,*range(121)),out=Path(m))
            run(pak/"group_moments.py",(m,),out=work)
        run(pak/"zfast.py",out=work)
        run(pak/"lower.py",("--batch","1"),out=work)
        for n,h in files.items():
            f=work/(n+".lean")
            if not f.exists():
                stage_template(pak/f.name,f)
            elif not fit(f,h):
                restore_lf(f)
            if not fit(f,h):
                raise SystemExit("generated source mismatch: "+n)
            dst=src/f.name
            if dst.exists() and not fit(dst,h):
                raise SystemExit("staging conflict: "+str(dst))
        for n in files:
            f=work/(n+".lean")
            dst=src/f.name
            if not dst.exists():
                f.replace(dst)
    print("157 exact North sources staged. No Lean run.")

if __name__=="__main__":
    main()

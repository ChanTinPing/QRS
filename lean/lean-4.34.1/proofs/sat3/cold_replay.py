#!/usr/bin/env python3
"""Cold whole-threshold replay from an already frozen final export index."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from verify_export import ROOT, source_roots, die

TOOLCHAIN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB_COMMIT = "d13f23b723b8a846827a245b89c10fc7d3f11612"
STD_AXIOMS = {"propext","Classical.choice","Quot.sound"}
THRESHOLD = "SATReverseThresholdActual"
PROBES = {"iidProperClauses","distinctSignedClauses","numericEnclosure",
          "strict_threshold_actual","proper_floor_actual"}
THRESHOLD_PROBES = {"threshold_enclosure","strict_threshold_actual","proper_floor_actual","count_threshold_actual"}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("index",type=Path)
    ap.add_argument("mathlib",type=Path)
    ap.add_argument("fresh_objects",type=Path)
    ap.add_argument("--lean",type=Path,required=True)
    ap.add_argument("--generated",type=Path)
    a=ap.parse_args()
    src,lib,obj,lean=map(Path.resolve,(a.source,a.mathlib,a.fresh_objects,a.lean))
    argv=[sys.executable,str(Path(__file__).with_name("verify_export.py")),str(src),"--index",str(a.index)]
    if a.generated is not None:
        argv += ["--generated",str(a.generated.resolve())]
    subprocess.run(argv,check=True)
    roots, selected = source_roots(src, a.generated)
    info=json.loads(a.index.read_text(encoding="utf-8"))
    lane={}
    for part in sorted(Path(__file__).resolve().parent.glob("closure-*.tsv")):
        for line in part.read_text(encoding="utf-8").splitlines():
            if line and not line.startswith("#"):
                mod,_,owner,_=line.split("\t")
                lane[mod]=owner
    if info.get("root")!=ROOT:
        die("not a whole-threshold index")
    if not lean.is_file() or not a.lean.is_absolute():
        die("--lean must select the absolute pinned toolchain executable")
    if TOOLCHAIN_COMMIT not in subprocess.check_output([str(lean),"--version"],text=True):
        die("Lean version/commit mismatch")
    if (obj.exists() or obj.is_relative_to(lib) or src.is_relative_to(lib)
            or any(obj.is_relative_to(p) for p in roots.values())):
        die("new objects must be in a separate nonexistent directory")
    revision = subprocess.check_output(["git","-C",str(lib),"rev-parse","--verify","HEAD^{commit}"],text=True).strip()
    if revision != MATHLIB_COMMIT:
        die("Mathlib revision mismatch")
    manifest=json.loads((lib/"lake-manifest.json").read_text(encoding="utf-8"))
    lp=[lib/".lake/build/lib/lean"]
    for pkg in manifest["packages"]:
        name=pkg["name"]
        if not re.fullmatch(r"[A-Za-z0-9_]+",name):
            die("unexpected public package name")
        candidates=[lib/".lake/packages"/name,lib.parent/name]
        present=dict.fromkeys(d.resolve() for d in candidates if d.is_dir() and d.resolve()!=lib)
        if not present:
            die("missing public Mathlib dependency checkout: "+name)
        for dependency in present:
            if pkg.get("type")=="git" and pkg.get("rev"):
                rev=subprocess.check_output(["git","-C",str(dependency),"rev-parse","--verify","HEAD^{commit}"],text=True).strip()
                if rev!=pkg["rev"]:
                    die("public dependency revision mismatch: "+name)
            built=dependency/".lake/build/lib/lean"
            if built.is_dir() and built not in lp:
                lp.append(built)
    if not lp[0].is_dir() or not (lp[0]/"Mathlib").is_dir():
        die("missing trusted Mathlib objects")
    for p in lp:
        for data in info["modules"].values():
            if (p/Path(data["file"]).with_suffix(".olean")).exists():
                die("project object shadows fresh replay: "+str(p/data["file"]))
    volume = obj.parent
    while not volume.is_dir():
        volume = volume.parent
    if shutil.disk_usage(volume).free < 4 * 1024**3:
        die("need at least 4 GiB free on the fresh object volume after source preparation")
    obj.mkdir(parents=True)
    env=dict(os.environ)
    for k in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_ABORT_ON_PANIC"):
        env.pop(k,None)
    env["LEAN_PATH"]=os.pathsep.join(map(str,[obj,*lp]))
    nprobes = 0
    for rank,m in enumerate(info["topological"],1):
        f=Path(info["modules"][m]["file"])
        out=(obj/f).with_suffix(".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        source_root = roots[selected[m]]
        implicit = "true" if lane[m] == "A" else "false"
        command=[str(lean),"-j1","-DwarningAsError=true","-DautoImplicit="+implicit,
                 "--root="+str(source_root),"-o",str(out),str(source_root/f)]
        print(rank,m,flush=True)
        wanted = PROBES if m == ROOT else THRESHOLD_PROBES if m == THRESHOLD else None
        if wanted is None:
            subprocess.run(command,cwd=obj,env=env,check=True)
        else:
            last=subprocess.check_output(command,cwd=obj,env=env,text=True,stderr=subprocess.STDOUT)
            print(last,end="")
            got=set()
            for line in last.splitlines():
                match=re.fullmatch(r"'(.+)' depends on axioms: \[(.*?)\]",line.strip())
                if match:
                    what=match.group(1).split(".")[-1]
                    allowed={x.strip() for x in match.group(2).split(",") if x.strip()}
                    if what not in wanted or not allowed<=STD_AXIOMS or what in got:
                        die("unexpected axiom report: "+line)
                    got.add(what)
                else:
                    match=re.fullmatch(r"'(.+)' does not depend on any axioms",line.strip())
                    if match:
                        what=match.group(1).split(".")[-1]
                        if what not in wanted or what in got:
                            die("unexpected axiom report: "+line)
                        got.add(what)
            if got!=wanted:
                die("missing or unexpected axiom probes: "+str(got))
            nprobes += len(got)
    print("COLD LEAN PASS:",len(info["topological"]),"fresh modules;",nprobes,"axiom probes")

if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Cold whole-threshold replay from an already frozen final export index."""
import argparse
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import csv
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from verify_export import ROOT, source_roots, die

TOOLCHAIN_COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB_COMMIT = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
STD_AXIOMS = {"propext","Classical.choice","Quot.sound"}
THRESHOLD = "SATReverseThresholdActual"
PROBES = {"iidProperClauses","distinctSignedClauses","numericEnclosure",
          "strict_threshold_actual","proper_floor_actual"}
THRESHOLD_PROBES = {"threshold_enclosure","strict_threshold_actual","proper_floor_actual","count_threshold_actual"}

def audit_axiom_reports(output, wanted):
    # Lean 4.37.1 can wrap a long axiom list across several lines.
    report = re.compile(
        r"^'(?P<name>[^\n]+)' "
        r"(?:depends on axioms:[ \t]*\[(?P<axioms>[^\[\]]*)\]|does not depend on any axioms)[ \t]*$",
        re.MULTILINE,
    )
    got = set()
    for match in report.finditer(output):
        name = match["name"].split(".")[-1]
        allowed = {part.strip() for part in (match["axioms"] or "").split(",") if part.strip()}
        if name not in wanted or name in got or not allowed <= STD_AXIOMS:
            die("unexpected axiom report: " + match[0])
        got.add(name)
    if got != wanted:
        die("missing or unexpected axiom probes: " + str(got))
    return len(got)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("index",type=Path)
    ap.add_argument("mathlib",type=Path)
    ap.add_argument("fresh_objects",type=Path)
    ap.add_argument("--lean",type=Path,required=True)
    ap.add_argument("--generated",type=Path)
    ap.add_argument("--jobs",type=int,default=1,help="maximum simultaneous Lean processes (default: 1)")
    a=ap.parse_args()
    if a.jobs < 1:
        ap.error("--jobs must be positive")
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
    # A recoverable Lean panic must not qualify as a strict release pass.
    env["LEAN_ABORT_ON_PANIC"]="1"
    def build(m):
        f=Path(info["modules"][m]["file"])
        out=(obj/f).with_suffix(".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        source_root = roots[selected[m]]
        implicit = "true" if lane[m] == "A" else "false"
        command=[str(lean),"-j1","-DwarningAsError=true","-DautoImplicit="+implicit,
                 "--root="+str(source_root),"-o",str(out),str(source_root/f)]
        wanted = PROBES if m == ROOT else THRESHOLD_PROBES if m == THRESHOLD else None
        if wanted is None:
            subprocess.run(command,cwd=obj,env=env,check=True)
            return 0
        else:
            result=subprocess.run(command,cwd=obj,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            last=result.stdout
            print(last,end="",flush=True)
            result.check_returncode()
            return audit_axiom_reports(last, wanted)

    def parallel():
        ranks = {m: i for i, m in enumerate(info["topological"], 1)}
        remaining = {}
        children = defaultdict(list)
        for m in ranks:
            local = [n for n in info["modules"][m]["imports"] if n in ranks]
            remaining[m] = len(local)
            for n in local:
                children[n].append(m)
        # The historical report is only a scheduling hint. Every object still
        # rebuilds strictly from the pinned source, regardless of task order.
        timings = Path(__file__).with_name("checks") / "windows-2026-12-15" / "verified.tsv"
        cost = {}
        if timings.is_file():
            with timings.open(encoding="utf-8", newline="") as report:
                cost = {row["module"]: float(row["seconds"])
                        for row in csv.DictReader(report, delimiter="\t")}
        # Long kernel computations have highly variable memory use. This
        # heuristic affects scheduling only; every proof still replays.
        known_heavy = {"Response.SATModel.CertifiedTable", "Response.SATModel.Blocks",
                       "Response.SATModel.Room72"}
        def heavy(m):
            return m in known_heavy or cost.get(m, 0.0) >= 70.0
        critical = {}
        for m in reversed(ranks):
            critical[m] = cost.get(m, 1.0) + max((critical[n] for n in children[m]), default=0.0)
        ready = [(-critical[m], rank, m) for m, rank in ranks.items() if not remaining[m]]
        heapq.heapify(ready)
        nprobes = built = 0
        active = {}
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            while ready or active:
                while ready and len(active) < a.jobs:
                    if any(heavy(m) for m in active.values()) or (active and heavy(ready[0][2])):
                        break
                    _, rank, m = heapq.heappop(ready)
                    print(rank, m, flush=True)
                    active[pool.submit(build, m)] = m
                completed, _ = wait(active, return_when=FIRST_COMPLETED)
                for job in completed:
                    m = active.pop(job)
                    # Raise failures before freeing any of the failed module’s dependants.
                    nprobes += job.result()
                    built += 1
                    for n in children[m]:
                        remaining[n] -= 1
                        if not remaining[n]:
                            heapq.heappush(ready, (-critical[n], ranks[n], n))
        if built != len(ranks):
            die("not every project module was built")
        return nprobes

    if a.jobs == 1:
        nprobes = 0
        for rank, m in enumerate(info["topological"], 1):
            print(rank, m, flush=True)
            nprobes += build(m)
    else:
        nprobes = parallel()
    if nprobes != len(PROBES) + len(THRESHOLD_PROBES):
        die("wrong final axiom-probe count")
    print("COLD LEAN PASS:",len(info["topological"]),"fresh modules;",nprobes,"axiom probes")

if __name__=="__main__":
    main()

"""Bundle the frozen 121 rows from make_moments_all.py without changing any declaration.
Usage: python3 group_moments.py /path/to/rows [--build] [--driver run].
Build in a fresh directory when inputs or imports change.
"""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("root",type=Path)
p.add_argument("--build",action="store_true")
p.add_argument("--driver",default="run")
a=p.parse_args()
def digest(x):return hashlib.sha256(Path(x).read_bytes()).hexdigest()
def module(name, lines):
    path=Path(name+".lean")
    data="\n".join(lines)+"\n"
    if not path.is_file() or path.read_text()!=data:path.write_text(data)
    out=Path(name+".olean")
    receipt=Path(name+".rc")
    if not a.build:return
    if receipt.exists() and out.exists():
        r=json.loads(receipt.read_text())
        if r["src"]==digest(path) and r["olean"]==digest(out):
            print("reused",name,flush=True)
            return
    log=Path(name+".log")
    with log.open("w") as f:
        rc=subprocess.run(["bash",a.driver,name],stdout=f,stderr=subprocess.STDOUT).returncode
    result=log.read_text()
    print(result[:800],flush=True)
    assert rc==0 and "error" not in result.lower() and "warning" not in result.lower()
    receipt.write_text(json.dumps(dict(src=digest(path),olean=digest(out),log=result)))
names=[]
for g in range(0,121,12):
    name=f"RayMomPacked{g}"
    names.append(name)
    body=["import NorthBytes"]
    for s in range(g,min(g+12,121)):
        src=(a.root/f"RayMom{s}.lean").read_text().splitlines()
        assert src[0]=="import NorthBytes"
        body.extend(src[1:])
    module(name,body)
allrows=(a.root/"RayMomAll.lean").read_text().splitlines()
assert [s for s in allrows if s.startswith("import ")]==[f"import RayMom{s}" for s in range(121)]
module("RayMomPackedAll",["import "+n for n in names]+[s for s in allrows if not s.startswith("import ")])

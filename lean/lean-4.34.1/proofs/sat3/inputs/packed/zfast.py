"""Produce the indexed moment view and check it against the root packed rows.
No moment literals are introduced by this script.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,re
p=argparse.ArgumentParser()
p.add_argument("--driver",default="run")
p.add_argument("--build",action="store_true")
a=p.parse_args()
assert __debug__

def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def compile_one(name,lines):
    path=Path(name+".lean")
    src="\n".join(lines)+"\n"
    if not path.exists() or path.read_text()!=src:path.write_text(src)
    if not a.build:return
    receipt=Path(name+".rc")
    out=Path(name+".olean")
    if receipt.exists() and out.exists():
        r=json.loads(receipt.read_text())
        if r['src']==digest(path) and r["olean"]==digest(out):
            print("reused",name,flush=True)
            return
    log=Path(name+".log")
    with log.open("w") as f:
        rc=subprocess.run(["bash",a.driver,name],stdout=f,stderr=subprocess.STDOUT).returncode
    res=log.read_text()
    print(res[:800],flush=True)
    assert rc==0 and "error" not in res.lower() and "warning" not in res.lower()
    reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",res)
    assert reports and all({k.strip() for k in s.split(",")} <= {"propext","Classical.choice","Quot.sound"} for _,s in reports)
    receipt.write_text(json.dumps(dict(src=digest(path),olean=digest(out),log=res),sort_keys=True)+"\n")

def lookup(xs,i0=0):
    if len(xs)==1:return xs[0]
    j=len(xs)//2
    return f"(bif Nat.ble {i0+j} a then {lookup(xs[j:],i0+j)} else {lookup(xs[:j],i0)})"

pre=['set_option maxRecDepth 8192','set_option maxHeartbeats 0','set_option Elab.async false',
     'namespace NorthCert.Kernel','open RayMom']
post=['end NorthCert.Kernel']
indexed=['import RayMomPackedAll','import NorthKernelCheck']+pre
for s in range(121):
    indexed.append(f'def zView{s} (a : Nat) : Nat := '+lookup([f'v{s}_{t}' for t in range(121)]))
indexed.append('def zView (a : Nat) : Nat → Nat := '+lookup([f'zView{s}' for s in range(121)]))
indexed+=['''
def agree (a b : ℕ) : Prop :=
  ∀ s : ℕ, a ≤ s → s < b → ∀ t : ℕ, t < 121 → zView s t = z s t

theorem join_agree {a b c : ℕ} (x : agree a b) (y : agree b c) : agree a c := by
  intro s lo hi
  exact (lt_or_ge s b).elim (x s lo) (fun h => y s h hi)

theorem leaf_agree {a : ℕ}
    (h : below (fun t => zView a t == z a t) 121) : agree a (a+1) := by
  intro s lo hi t ht
  have he : s = a := by omega
  subst s
  exact beq_iff_eq.mp (below_iff.mp h t ht)

#print axioms leaf_agree''']+post
compile_one("NorthZView",indexed)
def combine(a,b,name):
    if a+1==b:return f"{name}{a}"
    mid=(a+b)//2
    return f"(join_agree {combine(a,mid,name)} {combine(mid,b,name)})"
names=[]
for k in range(0,121,20):
    lines=["import NorthZView"]+pre
    stop=min(121,k+20)
    for i in range(k,stop):
        lines.append(f"theorem stepZ{i} : agree {i} {i+1} := leaf_agree (by decide +kernel)")
    lines+=[f"theorem blockZ{k//20} : agree {k} {stop} := {combine(k,stop,'stepZ')}",f"#print axioms blockZ{k//20}"]+post
    names.append(f"NorthProofZ{k}")
    compile_one(names[-1],lines)
lines=["import "+n for n in names]+pre+[f"theorem zProof : agree 0 121 := {combine(0,len(names),'blockZ')}","#print axioms zProof"]+post
compile_one("NorthZAll",lines)

"""Build exact lower-triangle checks against the generated integer matrix and upper moments.
Both arrays of binomial coefficients are computed in the kernel. Use a clean
build after modifying any dependency. For restart, keep both logs and receipts.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,re
p=argparse.ArgumentParser()
p.add_argument("--driver",default="run")
p.add_argument("--batch",default=1,type=int)
p.add_argument("--first",default=0,type=int)
p.add_argument("--stop",default=78,type=int)
p.add_argument("--build",action="store_true")
a=p.parse_args()
assert __debug__ and 0 <= a.first < a.stop <= 78 and 1 <= a.batch <= 32 and 32%a.batch==0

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

start=['set_option maxHeartbeats 0','set_option maxRecDepth 20000','set_option Elab.async false',
       'open Response.SATSign.Middle.NorthFinite','namespace NorthCert.Kernel']
srcImports=Path("NorthAllProducts.lean").read_text().splitlines()
pred='(fastLower (coeff 2) (coeff 0) zView)'
for k in range(a.first,a.stop):
    mod=f'NorthBlock{k}' if f'import NorthBlock{k}' in srcImports else f'NorthWave{k//4*4}'
    assert f'import {mod}' in srcImports
    lines=['import NorthKernelNat','import NorthZView',f'import {mod}']+start+[f'namespace Read{k}']
    for j in range(0,32,a.batch):
        i=32*k+j
        lines.append(f'def part{j} : List ℕ := ['+', '.join(f'Block{k}.z{i+h}' for h in range(a.batch))+']')
        lines.append(f'theorem hit{j} : allRows {pred} {i} part{j} := by decide +kernel')
    lines += ['def tail32 : List ℕ := []',f'theorem ok32 : allRows {pred} {32*k+32} tail32 := rfl']
    for j in reversed(range(0,32,a.batch)):
        lines+=[f'def tail{j} : List ℕ := part{j} ++ tail{j+a.batch}',
                f'theorem ok{j} : allRows {pred} {32*k+j} tail{j} := allRows_append hit{j} ok{j+a.batch} rfl']
    lines += [f'theorem ok : allRows {pred} {32*k} Block{k}.rows := ok0',
              '#print axioms ok',f'end Read{k}','end NorthCert.Kernel']
    compile_one(f"NorthRead{k}",lines)
if a.stop==78 and a.first==0:
    lines=['import NorthAllProducts','import NorthZAll','import NorthKernelRows']+[f"import NorthRead{k}" for k in range(78)]+start
    lines += [f'theorem read78 : allRows {pred} 2496 xs78 := rfl']
    for k in reversed(range(78)):
        lines.append(f'theorem read{k} : allRows {pred} {32*k} xs{k} := allRows_append Read{k}.ok read{k+1} rfl')
    lines += ['open Response.SATSign.Middle.NorthFinite.Atom','theorem off_diagonal (M : ℕ → ℕ → ℕ → ℝ) (h : ZSpec M RayMom.z) :',
              '    ∀ i j : RayIndex, j < i → scaleEta * kernelRead M (rayS i) (rayT i) (rayS j) (rayT j) ≤',
              '      decodeZ rayY (A i j)*weight (rayS i) :=',
              '  by',
              '    have hm : ZSpec M zView := by',
              '      intro s t hs ht',
              '      rw [zProof s (by omega) (by omega) t (by omega)]',
              '      exact h s t hs ht',
              '    have hc := read0',
              '    rw [fastLower_eq] at hc',
              '    exact rows_upper M zView (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hm hc hlen',
              '#print axioms off_diagonal','end NorthCert.Kernel']
    compile_one('NorthReadAll',lines)

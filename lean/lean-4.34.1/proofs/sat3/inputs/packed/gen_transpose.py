"""Compile 32×32 little-endian 64-bit word bit-swap plan. 
Every 1024 positions are verified against the mathematically requested permutation.
"""
from pathlib import Path
def raw(words):
    return 'raw64 "'+''.join('ffffffffffffffff' if x else '0000000000000000' for x in words)+'"'
s=['import NorthButterfly','namespace NorthCert.Sym','set_option maxHeartbeats 0','set_option maxRecDepth 20000']
for j in range(5):
    s.append(f'def step{j} : Step := ⟨{31<<j},')
    offsets=[((i>>j)&1)-((i>>(j+5))&1) for i in range(1024)]
    s.append(',\n'.join(raw([x==d for x in offsets]) for d in (0,1,-1))+ '⟩')
s+=['def plan : List Step := [step0,step1,step2,step3,step4]',
    'def tx (z : ℕ) : ℕ := applyPlan plan z',
    'def validCols (k : ℕ) : Bool := (List.range 32).all (fun i => checks plan (32*k+i) (32*i+k))']
for k in range(32):
    s.append(f'theorem checked{k} : validCols {k} := by decide +kernel')
s.append('''theorem validAll : ∀ k : Fin 32, validCols k.val := by
  intro k
  have main : (k.val=0'''+''.join(f' ∨ k.val={j}' for j in range(1,32))+''') := by omega
  rcases main with '''+'|'.join(['h']*32)+' <;> rw [h]')
s+= [f'  · exact checked{k}' for k in range(32)]
s+=['''theorem tx_eq (z i j : ℕ) (hi : i<32) (hj : j<32) :
    Response.SATSign.Middle.NorthFinite.Pack.Batch.pick (tx z) (32*i+j) =
    Response.SATSign.Middle.NorthFinite.Pack.Batch.pick z (32*j+i) := by
  have h := validAll ⟨i,hi⟩
  simp only [validCols,List.all_eq_true,List.mem_range] at h
  exact checks_eq (h j hj) z

#print axioms tx_eq
end NorthCert.Sym''']
Path('NorthPlan.lean').write_text('\n'.join(s)+'\n')

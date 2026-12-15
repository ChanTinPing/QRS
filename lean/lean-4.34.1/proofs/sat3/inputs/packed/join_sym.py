"""Compile upper-triangular block comparisons, or a small independent pilot."""
from pathlib import Path
import sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 78
assert 1<=n<=78
s=['import NorthSymmetry']
if n==78:
    s+=['import NorthAllProducts']
else:
    s+=[f'import NorthBlock{k}' for k in range(n)]
s+=['set_option maxHeartbeats 0','set_option maxRecDepth 24000','namespace NorthCert','open _root_.NorthCert.Sym',
    f'def rows{n} : List (List ℕ) := []',
    f'theorem okS{n} : syms {n} rows{n} := by rfl']
for k in reversed(range(n)):
    s+=[f'def rows{k} : List (List ℕ) := Block{k}.rows :: rows{k+1}',
        f'theorem row{k} : against Block{k}.rows {k} {k} rows{k} := by decide +kernel',
        f'theorem okS{k} : syms {k} rows{k} := by',
        f'  rw [rows{k},syms,Bool.and_eq_true]; exact ⟨row{k},okS{k+1}⟩']
if n==78:
    s+=[
    'theorem hrows : rows0.all (fun xs=>decide (xs.length=32)) := by decide +kernel',
    'theorem hcount : rows0.length = 78 := by decide +kernel',
    'theorem flat : rows0.flatten=xs0 := by']
    s+=[f'  have eq{n} : rows{n}.flatten=xs{n} := rfl']
    for k in reversed(range(n)):
        s+=[f'  have eq{k} : rows{k}.flatten=xs{k} := by rw [rows{k},List.flatten_cons,eq{k+1},xs{k}]']
    s+=['  exact eq0','theorem A_symmetric (i j : Fin 2496) : A i j = A j i := by',
        '  have hh := matrix_symm hrows hcount okS0 i j',
        '  rw [flat] at hh','  exact hh','#print axioms A_symmetric']
else:
    s+=['#print axioms okS0']
s+=['end NorthCert']
Path(('NorthSymAll' if n==78 else 'NorthSymPilot')+'.lean').write_text('\n'.join(s)+'\n')

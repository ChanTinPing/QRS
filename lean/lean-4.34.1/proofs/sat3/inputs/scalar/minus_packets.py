"""Generate exact packed moment witnesses for SATDotNorthMinusPack.
Pass the path to verify_null_arm.py. The resulting Lean receipts are
kernel-evaluated. Run in a fresh output directory with its dependencies.
"""
import ast
import sys
from pathlib import Path

arms = next(ast.literal_eval(t.value)
            for t in ast.parse(Path(sys.argv[1]).read_text()).body
            if isinstance(t, ast.Assign)
            and getattr(t.targets[0], "id", None) == "armraw")
E, R, B = 10**22, 2**832, 2**896

def packet(a,wa,b,wb):
    d = E*(a+b)-a*b
    v = a*(E-b)
    q = wa*wb*R//(E*E)
    chunks = []
    for k in range(427):
        chunks.append(q.to_bytes(112, 'little'))
        q = q*v//d
    return int.from_bytes(b''.join(chunks), 'little')

def lit(x):
    s=format(x,'095648x')
    return 'raw64 "' + ''.join(s[k:k+16] for k in reversed(range(0,len(s),16))) + '"'

values = [sum(packet(*a,*b) for b in arms) for a in arms]
head = """namespace Response.SATSign.Middle.NorthFinite.Arms
set_option maxRecDepth 12000
set_option maxHeartbeats 0
"""
end = 'end Response.SATSign.Middle.NorthFinite.Arms\n'

def write(name, text):
    Path('SATDotNorthMinus'+name+'.lean').write_text(text+end)

write('Row', 'import SATDotNorthMinusPack\nimport NorthBytes\n'+head+"""

def full (i : Idx) (m a : ℕ) := (step i)^[m] a

theorem packet_sum (i : Idx) (m n a : ℕ) :
    packet i (m+1+n) a = packet i m a + B^(m+1)*packet i n (full i (m+1) a) := by
  induction m generalizing a with
  | zero =>
    rw [show 0 + 1 + n = n+1 by omega,packet,packet,pow_one]
    all_goals rfl
  | succ m ih =>
    rw [show m.succ+1+n=m+1+n+1 by omega,packet,ih,
      show packet i (m+1) a = a+B*packet i m (step i a) by rfl,
      show full i (m+2) a = full i (m+1) (step i a) by rfl,pow_succ B (m+1)]
    ring

def chunk (i : Idx) : ℕ → ℕ → ℕ
  | 0, a => packet i 6 a
  | n+1, a => packet i 20 a + B^21*chunk i n (full i 21 a)

theorem chunk_eq (i : Idx) (n a : ℕ) : packet i (n*21+6) a = chunk i n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ*21+6=20+1+(n*21+6) by omega,packet_sum,ih,chunk]

def quickRow (x : Fin 62) := (List.ofFn fun y : Fin 62 => chunk (x,y) 20 (seed (x,y))).sum

theorem minusRow_eq (x : Fin 62) : minusRow x = quickRow x := by
  exact congrArg (fun f : Fin 62 → ℕ => (List.ofFn f).sum)
    (funext fun y => chunk_eq (x,y) 20 (seed (x,y)))

lemma rows_reshape (f : Idx → ℕ) :
    ∑ i, f i = ((List.ofFn (fun i : Fin 62 => i)).map
      (fun x => (List.ofFn (fun y : Fin 62 => f (x,y))).sum)).sum := by
  simp only [Fintype.sum_prod_type,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

theorem rows_sum :
    packed 426 seed = ((List.ofFn (fun i : Fin 62 => i)).map minusRow).sum :=
  rows_reshape fun i => packet i 426 (seed i)
""")
imports = ''
for k in [0,*range(1,62,6)]:
    name = f'Rows{k}'
    imports += f'import SATDotNorthMinus{name}\n'
    write(name, 'import SATDotNorthMinusRow\n'+head+''.join(
        f'def p{i} : ℕ := {lit(values[i])}\ntheorem r{i} : minusRow {i} = p{i} := (minusRow_eq {i}).trans (by decide +kernel)\n'
        for i in range(k,1 if k == 0 else min(k+6,62))))
write('Actual', imports+'import Mathlib.Data.List.OfFn\nimport Mathlib.Tactic.FinCases\n'+head+f"""
def actual : ℕ := {lit(sum(values))}
def recorded : List ℕ := [{','.join(f'p{i}' for i in range(62))}]
def initial : Fin 62 → ℕ := recorded.get

set_option maxHeartbeats 1200000
theorem minusRow_initial (x : Fin 62) : minusRow x = initial x := by
  fin_cases x
{chr(10).join(f'  · exact r{i}' for i in range(62))}

lemma list_eq : ((List.ofFn (fun i : Fin 62 => i)).map minusRow) = recorded := by
  rw [List.map_ofFn]
  have hl : List.ofFn minusRow = List.ofFn initial := congrArg List.ofFn (funext minusRow_initial)
  have hr : List.ofFn initial = recorded := List.ofFn_get recorded
  exact hl.trans hr

theorem packed_value : packed 426 seed = actual :=
  by
    have ha : recorded.sum = actual := by decide +kernel
    exact rows_sum.trans ((congrArg List.sum list_eq).trans ha)

#print axioms packed_value
#print axioms minusRow_initial
""")

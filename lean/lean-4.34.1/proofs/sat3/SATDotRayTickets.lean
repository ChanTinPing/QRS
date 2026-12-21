module

public import SATDotRayPackBase
public import SATDotNorthMinusPack
public import NorthBytes
@[expose] public section

/-! True conditional rows can be certified in disjoint, independently
replayable blocks. No native_decide or cryptographic digest is required. -/
namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Atom Arms Pack
set_option exponentiation.threshold 2000
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem start_actual : Start (initTable minusRow) := by
  intro x j hj
  have h := minusRow_bound x (k:=j) (by omega)
  rw [row_zero]
  change Near ((_ : ℝ) * R) (read (minusRow x) j) 32767
  have hc : (j:ℝ) ≤ 248 := by exact_mod_cast hj
  constructor <;> linarith only [h.1,h.2,hc]

abbrev Inputs := List (ℕ × ℕ)

def input (x : Fin 62) : ℕ × ℕ := (coeffL x, minusRow x)
def evalSeed (d : Inputs) (i : ℕ) := (d.map fun p => step p.1 p.2 i).sum

def testRows (d : Inputs) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, z::zs => (evalSeed d i == z) && testRows d (i+1) zs

theorem testRows_get {d : Inputs} {i : ℕ} {xs : List ℕ}
    (h : testRows d i xs = true) (k : ℕ) (hk : k < xs.length) :
    evalSeed d (i+k) = xs[k] := by
  induction xs generalizing k i with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [testRows,Bool.and_eq_true,beq_iff_eq] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [List.getElem_cons_succ,show i+k.succ=i+1+k by omega]
      exact ih h.2 k (Nat.lt_of_succ_lt_succ hk)

def Values (d : Inputs) (L : List ℕ) : Prop :=
  ∀ i, i ≤ 124 → evalSeed d i = L[i]?.getD 0

theorem testYield {d : Inputs} {L : List ℕ} (h : testRows d 0 L = true)
    (hl : L.length = 125) : Values d L := by
  intro i hi
  have h' : i < L.length := by omega
  rw [List.getElem?_eq_getElem h', Option.getD_some]
  simpa only [zero_add] using testRows_get h i h'

theorem input_values (i : ℕ) :
    sumRow minusRow i = evalSeed (List.ofFn input) i := by
  unfold evalSeed input sumRow
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

theorem eval_append (d e : Inputs) (i : ℕ) :
    evalSeed (d ++ e) i = evalSeed d i + evalSeed e i := by
  simp only [evalSeed,List.map_append,List.sum_append]

#print axioms testYield
#print axioms start_actual
#print axioms input_values
end Response.SATSign.Middle.NorthFinite.RayMoment

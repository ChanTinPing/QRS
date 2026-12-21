module

public import Response.SATModel.UnitEntry
@[expose] public section

/-!
# Two-column finite comparison

The same unperturbed table is reused on both probe sides. Extraction,
subtraction and absolute value are done *after* aggregation. This is a
single integer check, not a check of floating-point proposals.
-/

namespace Response.SATModel.Field.Mesh
open Poles Pack

def changeNum (a k : ℕ) : ℤ :=
  (amount a 100 k:ℤ) + amount 100 a k - 2*(amount 100 100 k:ℤ)

def defect (a : ℕ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  entryNumer a i * charge (i+1) * 10^17 -
    (changeNum a (i+1)*10^17 + ((i:ℤ)+1)*v i*charge (i+1)) * unitDen a i

def tiny (a : ℕ) (v : ℕ → ℤ) (i : ℕ) : Prop :=
  |defect a v i| * 10^12 ≤ (charge (i+1):ℤ) * unitDen a i * 10^17

instance (a : ℕ) (v : ℕ → ℤ) (i : ℕ) : Decidable (tiny a v i) := by
  unfold tiny
  infer_instance

def ledgerOK : ℕ → Bool
  | 0 => true
  | k+1 => ledgerOK k && decide (tiny 69 sx k ∧ tiny 22 sy k)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
theorem golden : ledgerOK 62 = true := by decide +kernel

theorem good (i : ℕ) (hi : i < 62) : tiny 69 sx i ∧ tiny 22 sy i := by
  have prop {n : ℕ} (hp : ledgerOK n = true) (h : i < n) : tiny 69 sx i ∧ tiny 22 sy i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [ledgerOK,Bool.and_eq_true,decide_eq_true_eq] at hp
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hl|hl
      · exact ih hp.1 hl
      · exact hl ▸ hp.2
  exact prop golden hi

#print axioms good
end Response.SATModel.Field.Mesh

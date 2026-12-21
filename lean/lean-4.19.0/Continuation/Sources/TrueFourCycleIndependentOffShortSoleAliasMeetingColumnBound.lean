module

public import TrueFourCycleIndependentOffShortSoleAliasFullFootprintSplit
public import Mathlib.Data.Matrix.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators Matrix
noncomputable section

/-- Positive short link power. At least one move pays an entry
width; no asymptotic flatness assumption is used for short arms. -/
theorem off_short_link_one_entry_paid {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (D : ℝ) (hD : 0≤D)
    (hA : ∀ x y,0≤A x y) (hA₁ : ∀ x y,A x y≤1)
    (hRow : ∀ x,∑ y,A x y≤D) :
    ∀ k x y, (A^(k+1)) x y≤D^k := by
  intro k
  induction k with
  | zero => intro x y; simpa only [zero_add, pow_one,pow_zero] using hA₁ x y
  | succ k ih =>
    intro x y
    rw [pow_succ',Matrix.mul_apply]
    calc
      _ ≤ ∑ z,A x z*D^k := Finset.sum_le_sum fun z _=>
        mul_le_mul_of_nonneg_left (ih z y) (hA x z)
      _ = (∑ z,A x z)*D^k := (Finset.sum_mul ..).symm
      _ ≤ D^(k+1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (hRow x) (pow_nonneg hD _)

/-- Summing the common meeting vertex costs one inverse link width in
the normalized count. This holds for one zero-length arm; it is NOT
applied to the doubly empty bin. -/
theorem off_short_sole_alias_meeting_column_bound {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (D : ℝ) (hD : 0≤D) (hSym : Aᵀ=A)
    (hA : ∀ x y,0≤A x y) (hA₁ : ∀ x y,A x y≤1)
    (hRow : ∀ x,∑ y,A x y≤D) (a b : ℕ) (hLen : 0<a+b) (s t : V) :
    ∑ y,(A^a) s y*(A^b) t y≤D^(a+b-1) := by
  have hS : (A^b)ᵀ=A^b := by rw [Matrix.transpose_pow,hSym]
  have hE (y : V) : (A^b) t y=(A^b) y t :=
    congrArg (fun M : Matrix V V ℝ=>M y t) hS
  have hEq : (∑ y,(A^a) s y*(A^b) t y)=(A^(a+b)) s t := by
    rw [pow_add,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun y _=>congrArg ((A^a) s y*·) (hE y))
  rw [hEq]
  have hk : a+b-1+1=a+b := by omega
  simpa only [hk] using off_short_link_one_entry_paid A D hD hA hA₁ hRow (a+b-1) s t

end
end JSP960.TrueFourCycle

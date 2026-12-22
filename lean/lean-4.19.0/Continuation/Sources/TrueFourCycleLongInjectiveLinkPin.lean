module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An anchored repeat retains the destination. If the central loop
is short then the outside combined transition must be long. Conversely
the central loop may be long and the outside nonzero, not necessarily
long. The permitted endpoint closure is not priced by this lemma. -/
theorem longInjective_anchored_repeat_bill_window
    (K : Matrix I I ℝ) (hK : ∀ m x y,0≤(K^m) x y)
    (D F : ℝ) (q : ℕ) (u v : I) (l r t : ℕ)
    (R : ℕ) (hrR : r ≤ R) (hoR : l+t ≤ R)
    (hShort : ∀ m>0,m ≤ R → ∀ x y,(K^m) x y≤D)
    (hLong : ∀ m≥q,m ≤ R → ∀ x y,(K^m) x y≤F)
    (hr : 0<r) (hOut : 0<l+t)
    (hOne : q≤r ∨ q≤l+t) :
    (∑ z,(K^l) u z*(K^r) z z*(K^t) z v)≤D*F := by
  have step (B : ℝ) (hB : ∀ z,(K^r) z z≤B) :
      (∑ z,(K^l) u z*(K^r) z z*(K^t) z v)≤B*(K^(l+t)) u v := by
    calc
      _ ≤ ∑ z,B*((K^l) u z*(K^t) z v) := by
        refine sum_le_sum fun z _=>?_
        calc
          _ = (K^r) z z*((K^l) u z*(K^t) z v) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hB z) (mul_nonneg (hK l u z) (hK t z v))
      _ = _ := by rw [←mul_sum,←Matrix.mul_apply,←pow_add]
  rcases hOne with hL|hL
  · calc
      _ ≤ F*(K^(l+t)) u v := step F (fun z=>hLong r hL hrR z z)
      _ ≤ F*D := mul_le_mul_of_nonneg_left (hShort (l+t) hOut hoR u v)
        ((hK r u u).trans (hLong r hL hrR u u))
      _ = D*F := mul_comm _ _
  · exact (step D (fun z=>hShort r hr hrR z z)).trans
      (mul_le_mul_of_nonneg_left (hLong (l+t) hL hoR u v)
        ((hK r u u).trans (hShort r hr hrR u u)))

theorem longInjective_anchored_repeat_bill
    (K : Matrix I I ℝ) (hK : ∀ m x y,0≤(K^m) x y)
    (D F : ℝ) (q : ℕ) (u v : I) (l r t : ℕ)
    (hShort : ∀ m>0,∀ x y,(K^m) x y≤D)
    (hLong : ∀ m≥q,∀ x y,(K^m) x y≤F)
    (hr : 0<r) (hOut : 0<l+t)
    (hOne : q≤r ∨ q≤l+t) :
    (∑ z,(K^l) u z*(K^r) z z*(K^t) z v)≤D*F := by
  exact longInjective_anchored_repeat_bill_window K hK D F q u v l r t
    (r+(l+t)) (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    (fun p hp _ => hShort p hp) (fun p hp _ => hLong p hp) hr hOut hOne

/-- A fixed previously enrolled label at a strict interior time pays
one small entry and one mixed entry, with prescribed endpoints. -/
theorem longInjective_anchored_forbidden_bill_window
    (K : Matrix I I ℝ) (hK : ∀ m x y,0≤(K^m) x y)
    (D F : ℝ) (q : ℕ) (u z v : I) (l r : ℕ)
    (R : ℕ) (hrR : r ≤ R) (hoR : l ≤ R)
    (hShort : ∀ m>0,m ≤ R → ∀ x y,(K^m) x y≤D)
    (hLong : ∀ m≥q,m ≤ R → ∀ x y,(K^m) x y≤F)
    (hl : 0<l) (hr : 0<r) (hOne : q≤l ∨ q≤r) :
    (K^l) u z*(K^r) z v≤D*F := by
  rcases hOne with h|h
  · rw [mul_comm ((K^l) u z)]
    exact mul_le_mul (hShort r hr hrR z v) (hLong l h hoR u z) (hK l u z)
      ((hK r z v).trans (hShort r hr hrR z v))
  · exact mul_le_mul (hShort l hl hoR u z) (hLong r h hrR z v) (hK r z v)
      ((hK l u z).trans (hShort l hl hoR u z))

theorem longInjective_anchored_forbidden_bill
    (K : Matrix I I ℝ) (hK : ∀ m x y,0≤(K^m) x y)
    (D F : ℝ) (q : ℕ) (u z v : I) (l r : ℕ)
    (hShort : ∀ m>0,∀ x y,(K^m) x y≤D)
    (hLong : ∀ m≥q,∀ x y,(K^m) x y≤F)
    (hl : 0<l) (hr : 0<r) (hOne : q≤l ∨ q≤r) :
    (K^l) u z*(K^r) z v≤D*F := by
  exact longInjective_anchored_forbidden_bill_window K hK D F q u z v l r
    (l+r) (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    (fun p hp _ => hShort p hp) (fun p hp _ => hLong p hp) hl hr hOne

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleAdjacentMarginalPairingL1
public import TrueFourCycleAdjacentNativeGram
@[expose] public section

/-! Source-only reconstruction of the literal true passive-row bill.
The caller supplies occupancy, degree, and codegree bounds for the same host. -/
namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem true_adjacent_passive_absolute_row
    {V : Type*} [Fintype V] (A L : V→V→ℝ) (b : ℝ) (a c : V)
    (hA : ∀ u v,0≤A u v) (hL0 : ∀ u v,0≤L u v) (hL1 : ∀ u v,L u v≤A u v) :
    (∑ d,|(L c d-b)*(L d a-b)|)≤
      (∑ d,A c d*A d a)+|b| * ((∑ d,A c d)+(∑ d,A d a))+
        (Fintype.card V:ℝ)*|b|^2 := by
  have hEntry (u v : V) : |L u v-b|≤A u v+|b| := by
    have h := abs_sub_le (L u v) 0 b
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hL0 u v)] at h
    exact h.trans (add_le_add_right (hL1 u v) _)
  calc
    _ ≤ ∑ d,(A c d+|b|)*(A d a+|b|) := by
      refine sum_le_sum fun d _=>?_
      rw [abs_mul]
      exact mul_le_mul (hEntry c d) (hEntry d a) (abs_nonneg _)
        (add_nonneg (hA c d) (abs_nonneg b))
    _ = _ := by
      simp_rw [show ∀ x y : ℝ,(x+|b|)*(y+|b|)=
        x*y+(|b| * x+|b| * y)+|b|^2 by intro x y; ring]
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      ring

#print axioms true_adjacent_passive_absolute_row
end
end JSP960.TrueFourCycle
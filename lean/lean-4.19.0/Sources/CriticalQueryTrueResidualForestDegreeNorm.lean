module

public import CriticalQueryTrueResidualForestNormalizerBudget
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- The stationary weighted degree-field second moment has the same scale as
uniform degree variance if the maximum degree is at most C times the mean. -/
theorem forest_stationary_degree_l2 (H : Finset X) (A : X → X → ℝ) (D C : ℝ)
    (hD : 0 < D) (hN : 0 < (H.card : ℝ))
    (havg : ∑ x ∈ H, forestHostDegree H A x = (H.card:ℝ)*D)
    (hcap : ∀ x ∈ H, forestHostDegree H A x ≤ C*D) :
    forestExpect H (forestHostStationary H A) (fun x => (forestHostDegree H A x / D - 1)^2) ≤
      C * ((∑ x ∈ H, (forestHostDegree H A x / D - 1)^2)/(H.card:ℝ)) := by
  let u := fun x => (forestHostDegree H A x / D - 1)^2
  change (∑ x ∈ H, forestHostStationary H A x * u x) ≤ C*((∑ x ∈ H,u x)/(H.card:ℝ))
  rw [sum_div, mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← mul_div_assoc, mul_comm C, mul_div_assoc, mul_comm (u x)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold forestHostStationary
  rw [havg]
  have h := div_le_div_of_nonneg_right (hcap x hx) (mul_nonneg hN.le hD.le)
  refine h.trans_eq ?_
  field_simp [hD.ne',hN.ne']; ring

end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryTrueResidualForestHostStationary
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- The apparent linear term in degree fluctuations under the degree-size-biased
stationary mass is exactly the *uniform* normalized degree variance. -/
theorem forest_stationary_degree_excess (H : Finset X) (A : X → X → ℝ)
    (D : ℝ) (hD : D ≠ 0) (hN : (H.card : ℝ) ≠ 0)
    (havg : ∑ x ∈ H, forestHostDegree H A x = (H.card:ℝ) * D) :
    forestExpect H (forestHostStationary H A) (fun x => forestHostDegree H A x / D - 1) =
      (∑ x ∈ H, (forestHostDegree H A x / D - 1)^2) / (H.card : ℝ) := by
  let u := fun x => forestHostDegree H A x / D - 1
  have hu : ∑ x ∈ H, u x = 0 := by
    simp only [u, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, havg]
    field_simp
    simp
  unfold forestExpect
  calc
    _ = (∑ x ∈ H, ((u x)^2+u x)) / (H.card : ℝ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro x hx
      unfold forestHostStationary
      rw [havg]
      change forestHostDegree H A x / ((H.card:ℝ)*D) *
          (forestHostDegree H A x / D - 1) =
        ((forestHostDegree H A x / D-1)^2+(forestHostDegree H A x / D-1))/(H.card:ℝ)
      field_simp [hN,hD]; ring
    _ = _ := by rw [sum_add_distrib,hu,add_zero]

end
end JSP960.CriticalQuery.FixedSample

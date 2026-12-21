module

public import CriticalQueryTrueResidualForestHostHom
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestHostStationary (H : Finset X) (A : X → X → ℝ) (x : X) : ℝ :=
  forestHostDegree H A x / (∑ y ∈ H, forestHostDegree H A y)

theorem forest_host_transition_sum (H : Finset X) (A : X → X → ℝ) (x : X)
    (hx : forestHostDegree H A x ≠ 0) :
    ∑ y ∈ H, forestHostTransition H A x y = 1 := by
  simp only [forestHostTransition, ← sum_div]
  exact div_self hx

theorem forest_host_stationary_sum (H : Finset X) (A : X → X → ℝ)
    (hZ : (∑ y ∈ H, forestHostDegree H A y) ≠ 0) :
    ∑ x ∈ H, forestHostStationary H A x = 1 := by
  simp only [forestHostStationary, ← sum_div, div_self hZ]

theorem forest_host_stationary_exact (H : Finset X) (A : X → X → ℝ)
    (hA : ∀ x ∈ H, ∀ y ∈ H, A x y = A y x)
    (hd : ∀ x ∈ H, forestHostDegree H A x ≠ 0) (y : X) (hy : y ∈ H) :
    ∑ x ∈ H, forestHostStationary H A x * forestHostTransition H A x y =
      forestHostStationary H A y := by
  let Z := ∑ z ∈ H, forestHostDegree H A z
  calc
    _ = ∑ x ∈ H, A y x / Z := by
      apply sum_congr rfl
      intro x hx
      rw [← hA x hx y hy]
      change (forestHostDegree H A x / Z) * (A x y / forestHostDegree H A x) = _
      by_cases hZ : Z = 0
      · simp [hZ]
      · field_simp [hZ, hd x hx]; ring
    _ = _ := by rw [← sum_div]; rfl

end
end JSP960.CriticalQuery.FixedSample

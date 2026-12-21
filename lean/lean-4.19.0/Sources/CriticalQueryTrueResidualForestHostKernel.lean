module

public import CriticalQueryTrueResidualForestKernelL2
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_host_detailed_balance (H : Finset X) (A : X → X → ℝ)
    (hA : ∀ x ∈ H, ∀ y ∈ H, A x y = A y x)
    (hd : ∀ x ∈ H, forestHostDegree H A x ≠ 0) (x y : X) (hx : x ∈ H) (hy : y ∈ H) :
    forestHostStationary H A x * forestHostTransition H A x y =
      forestHostStationary H A y * forestHostTransition H A y x := by
  let Z := ∑ z ∈ H, forestHostDegree H A z
  change forestHostDegree H A x / Z * (A x y / forestHostDegree H A x) =
    forestHostDegree H A y / Z * (A y x / forestHostDegree H A y)
  by_cases hz : Z = 0
  · simp [hz]
  · rw [← hA x hx y hy]
    field_simp [hz, hd x hx, hd y hy]; ring

/-- Literal degree-weighted common neighbors, not ordinary codegree. -/
theorem forest_host_two_step_centered (H : Finset X) (A : X → X → ℝ) (y z : X) :
    forestKernelSquareCentered H (forestHostStationary H A) (forestHostTransition H A) y z =
      (∑ x ∈ H, A y x * A x z / forestHostDegree H A x) / forestHostDegree H A y -
        forestHostStationary H A z := by
  unfold forestKernelSquareCentered
  rw [sum_div]
  congr 1
  apply sum_congr rfl
  intro x hx
  unfold forestHostTransition
  ring

theorem forest_host_l2_of_weighted_codegrees (H : Finset X) (A : X → X → ℝ)
    (f : X → ℝ) (e : ℝ)
    (hA : ∀ x ∈ H, ∀ y ∈ H, A x y = A y x)
    (hd : ∀ x ∈ H, 0 < forestHostDegree H A x)
    (hZ : 0 < ∑ z ∈ H, forestHostDegree H A z)
    (h2 : ∀ y ∈ H, ∑ z ∈ H,
      |(∑ x ∈ H, A y x * A x z / forestHostDegree H A x) / forestHostDegree H A y -
        forestHostStationary H A z| ≤ e) :
    forestExpect H (forestHostStationary H A)
      (fun x => (∑ y ∈ H, (forestHostTransition H A x y-forestHostStationary H A y)*f y)^2)
      ≤ e * forestExpect H (forestHostStationary H A) (fun x => (f x)^2) := by
  apply forest_centered_l2_of_two_step
  · intro y hy
    exact div_nonneg (hd y hy).le hZ.le
  · exact forest_host_stationary_sum H A hZ.ne'
  · intro x hx y hy
    exact forest_host_detailed_balance H A hA (fun t ht=>(hd t ht).ne') x y hx hy
  · intro x hx
    exact forest_host_transition_sum H A x (hd x hx).ne'
  · intro y hy
    simpa only [forest_host_two_step_centered] using h2 y hy

end
end JSP960.CriticalQuery.FixedSample

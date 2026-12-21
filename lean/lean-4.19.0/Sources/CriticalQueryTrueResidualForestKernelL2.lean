module

public import CriticalQueryTrueResidualForestKernelSchur
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestKernelSquareCentered (H : Finset X) (w : X → ℝ) (P : X → X → ℝ) (y z : X) : ℝ :=
  (∑ x ∈ H,P y x * P x z)-w z

theorem forest_two_step_db (H : Finset X) (w : X → ℝ) (P : X → X → ℝ)
    (hdb : ∀ x ∈ H, ∀ y ∈ H, w x * P x y = w y * P y x)
    (y z : X) (hy : y ∈ H) (hz : z ∈ H) :
    w y * forestKernelSquareCentered H w P y z = w z * forestKernelSquareCentered H w P z y := by
  unfold forestKernelSquareCentered
  simp only [mul_sub, mul_sum]
  rw [mul_comm (w z) (w y)]
  congr 1
  apply sum_congr rfl
  intro x hx
  calc
    _ = (w y * P y x) * P x z := by ring
    _ = w x * P x z * P x y := by rw [hdb y hy x hx]; ring
    _ = _ := by rw [hdb x hx z hz]; ring

theorem forest_centered_l2_of_two_step (H : Finset X) (w : X → ℝ) (P : X → X → ℝ)
    (a : X → ℝ) (e : ℝ) (hw : ∀ x ∈ H, 0 ≤ w x) (hw1 : ∑ x ∈ H, w x = 1)
    (hdb : ∀ x ∈ H, ∀ y ∈ H, w x * P x y = w y * P y x)
    (hrow : ∀ x ∈ H, ∑ y ∈ H, P x y = 1)
    (h2 : ∀ y ∈ H, ∑ z ∈ H, |forestKernelSquareCentered H w P y z| ≤ e) :
    (∑ x ∈ H, w x * (∑ y ∈ H,(P x y-w y)*a y)^2) ≤ e*(∑ x ∈ H,w x*(a x)^2) := by
  let Q := fun x y => P x y-w y
  let C := forestKernelSquareCentered H w P
  have hEq : (∑ x ∈ H,w x*(∑ y ∈ H,Q x y*a y)^2) =
      ∑ y ∈ H, ∑ z ∈ H, w y*C y z*a y*a z := by
    simp only [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [sum_comm]
    apply sum_congr rfl
    intro z hz
    have hterm : (∑ x ∈ H, w x * (Q x z * a z * (Q x y * a y))) =
        (∑ x ∈ H, w x * Q x y * Q x z) * a y * a z := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro x hx
      ring
    rw [hterm]
    change (∑ x ∈ H,w x*(P x y-w y)*(P x z-w z))*a y*a z = _
    rw [forest_centered_kernel_gram H w P hw1 hdb hrow y z hy hz]
    rfl
  change (∑ x ∈ H,w x*(∑ y ∈ H,Q x y*a y)^2) ≤ _
  rw [hEq]
  apply forest_kernel_schur H w C a e hw _ h2
  intro y hy z hz
  have h := congrArg abs (forest_two_step_db H w P hdb y z hy hz)
  simpa only [abs_mul, abs_of_nonneg (hw y hy), abs_of_nonneg (hw z hz)] using h

end
end JSP960.CriticalQuery.FixedSample

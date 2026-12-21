module

public import CriticalQueryTrueResidualForestKernelGram
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Weighted reversible Schur estimate, for signed kernel entries. -/
theorem forest_kernel_schur (H : Finset X) (w : X → ℝ) (C : X → X → ℝ) (a : X→ℝ) (e : ℝ)
    (hw : ∀ y ∈ H, 0 ≤ w y)
    (hdb : ∀ y ∈ H, ∀ z ∈ H, w y * |C y z| = w z * |C z y|)
    (hrow : ∀ y ∈ H, ∑ z ∈ H, |C y z| ≤ e) :
    (∑ y ∈ H, ∑ z ∈ H, w y * C y z * a y * a z) ≤ e * ∑ y ∈ H, w y * (a y)^2 := by
  let B := fun y z => w y * |C y z| * (a y)^2
  have hsym : (∑ y ∈ H, ∑ z ∈ H, w y * |C y z| * (a z)^2) =
      ∑ y ∈ H, ∑ z ∈ H, B y z := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z hz
    exact sum_congr rfl (fun y hy=>by rw [hdb y hy z hz])
  calc
    _ ≤ ∑ y ∈ H, ∑ z ∈ H, w y * |C y z| * ((a y)^2+(a z)^2)/2 := by
      apply sum_le_sum
      intro y hy
      apply sum_le_sum
      intro z hz
      have habs := le_abs_self (w y * C y z * a y * a z)
      simp only [abs_mul, abs_of_nonneg (hw y hy)] at habs
      refine habs.trans ?_
      have h : |a y| * |a z| ≤ ((a y)^2+(a z)^2)/2 := by
        have h2 := sq_nonneg (|a y|-|a z|)
        rw [sub_sq, sq_abs, sq_abs] at h2
        linarith
      calc
        _ = (w y * |C y z|) * (|a y| * |a z|) := by ring
        _ ≤ (w y * |C y z|) * (((a y)^2+(a z)^2)/2) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (hw y hy) (abs_nonneg _))
        _ = _ := by ring
    _ = ∑ y ∈ H, ∑ z ∈ H, B y z := by
      simp only [← sum_div, mul_add, sum_add_distrib, hsym]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      have he : (∑ z ∈ H, B y z) = (w y * (a y)^2) * (∑ z ∈ H, |C y z|) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro z hz
        unfold B
        ring
      rw [he, mul_comm e]
      exact mul_le_mul_of_nonneg_left (hrow y hy) (mul_nonneg (hw y hy) (sq_nonneg _))

end
end JSP960.CriticalQuery.FixedSample

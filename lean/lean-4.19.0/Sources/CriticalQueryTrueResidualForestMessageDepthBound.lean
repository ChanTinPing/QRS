module

public import CriticalQueryTrueResidualForestMessageDuhamel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_kernel_sup_iterate (H : Finset X) (Q : X→X→ℝ) (f : X→ℝ)
    (B z : ℝ) (hB : 0 ≤ B) (hz : 0 ≤ z)
    (hrow : ∀ x ∈ H,forestRowAbs H Q x ≤ B) (hf : ∀ x ∈ H,|f x| ≤ z)
    (k : ℕ) (x : X) (hx : x ∈ H) : |forestKernelIterate H Q f k x| ≤ B^k*z := by
  induction k generalizing x with
  | zero => simpa only [forestKernelIterate,pow_zero,one_mul] using hf x hx
  | succ k ih =>
    unfold forestKernelIterate forestKernelApply
    calc
      _ ≤ ∑ y ∈ H,|Q x y| *|forestKernelIterate H Q f k y| := by
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun y=>Q x y*forestKernelIterate H Q f k y) H
      _ ≤ ∑ y ∈ H,|Q x y| *(B^k*z) :=
        sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (ih y hy) (abs_nonneg _))
      _ = forestRowAbs H Q x*(B^k*z) := by unfold forestRowAbs; rw [sum_mul]
      _ ≤ B*(B^k*z) := mul_le_mul_of_nonneg_right (hrow x hx) (mul_nonneg (pow_nonneg hB _) hz)
      _ = _ := by rw [pow_succ']; ring

/-- Cut the nonlinear message recursion k+1 layers below the root. Short
error terms use the absolute row bound and the one distant aggregate uses
signed spectral decay. This avoids a height-dependent crude max norm. -/
theorem forest_message_depth_mixing_bound (H : Finset X) (Q : X→X→ℝ) (w : X→ℝ)
    (g e : ℕ→X→ℝ) (z : ℕ→ℝ) (B δ : ℝ) (hB : 0≤B) (hδ : 0≤δ)
    (hw : ∀ y ∈ H,0<w y)
    (hrow : ∀ x ∈ H,forestRowAbs H Q x≤B)
    (hL2 : ∀ f : X→ℝ, (∑ x ∈ H,w x*(forestKernelApply H Q f x)^2) ≤
      δ*(∑ x ∈ H,w x*(f x)^2))
    (hrec : ∀ k x,g k x=e k x+forestKernelApply H Q (g (k+1)) x)
    (k : ℕ) (hz : ∀ j<k+1,0≤z j) (he : ∀ j<k+1,∀ x ∈ H,|e j x|≤z j)
    (x : X) (hx : x ∈ H) :
    |g 0 x| ≤ (∑ j ∈ range (k+1),B^j*z j) +
      Real.sqrt (∑ y ∈ H,Q x y ^ 2 / w y) *
        Real.sqrt (δ^k * (∑ y ∈ H,w y*(g (k+1) y)^2)) := by
  rw [forest_message_depth_expansion H Q g e hrec (k+1) x]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j hj
    have hj' := mem_range.mp hj
    exact forest_kernel_sup_iterate H Q (e j) B (z j) hB (hz j hj') hrow
      (he j hj') j x hx
  · exact forest_kernel_power_point_abs H Q w (g (k+1)) δ hδ hw hL2 k x

end
end JSP960.CriticalQuery.FixedSample

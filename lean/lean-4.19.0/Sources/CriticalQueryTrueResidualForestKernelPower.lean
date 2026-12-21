module

public import CriticalQueryTrueResidualForestFactorList
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestKernelApply (H : Finset X) (Q : X→X→ℝ) (f : X→ℝ) (x : X) : ℝ :=
  ∑ y ∈ H,Q x y * f y

def forestKernelIterate (H : Finset X) (Q : X→X→ℝ) (f : X→ℝ) : ℕ → X→ℝ
  | 0 => f
  | k+1 => forestKernelApply H Q (forestKernelIterate H Q f k)

theorem forest_kernel_point_abs (H : Finset X) (Q : X→X→ℝ) (w f : X→ℝ) (x : X)
    (hw : ∀ y ∈ H, 0 < w y) :
    |forestKernelApply H Q f x| ≤
      Real.sqrt (∑ y ∈ H,Q x y ^ 2 / w y) * Real.sqrt (∑ y ∈ H,w y * f y ^ 2) := by
  let g := fun y=> |Q x y| / Real.sqrt (w y)
  let h := fun y=> Real.sqrt (w y) * |f y|
  have hg : (∑ y ∈ H, (g y)^2) = ∑ y ∈ H, (Q x y)^2 / w y := by
    apply sum_congr rfl
    intro y hy
    simp [g,div_pow,sq_abs,Real.sq_sqrt (hw y hy).le]
  have hh : (∑ y ∈ H, (h y)^2) = ∑ y ∈ H,w y * (f y)^2 := by
    apply sum_congr rfl
    intro y hy
    simp [h,mul_pow,sq_abs,Real.sq_sqrt (hw y hy).le]
  calc
    _ ≤ ∑ y ∈ H, |Q x y * f y| := abs_sum_le_sum_abs _ _
    _ = ∑ y ∈ H,g y * h y := by
      apply sum_congr rfl
      intro y hy
      rw [abs_mul]
      dsimp only [g,h]
      field_simp [(Real.sqrt_pos.2 (hw y hy)).ne']; ring
    _ ≤ _ := by rw [←hg,←hh]; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem forest_kernel_l2_iterate (H : Finset X) (Q : X→X→ℝ) (w f : X→ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hL2 : ∀ g : X→ℝ, (∑ x ∈ H,w x*(forestKernelApply H Q g x)^2) ≤
      δ*(∑ x ∈ H,w x*(g x)^2)) (k : ℕ) :
    (∑ x ∈ H,w x*(forestKernelIterate H Q f k x)^2) ≤
      δ^k * (∑ x ∈ H,w x*(f x)^2) := by
  induction k with
  | zero => simp [forestKernelIterate]
  | succ k hk =>
    change (∑ x ∈ H,w x*(forestKernelApply H Q (forestKernelIterate H Q f k) x)^2) ≤ _
    exact (hL2 _).trans ((mul_le_mul_of_nonneg_left hk hδ).trans_eq (by rw [pow_succ']; ring))

/-- Quantitative many-step mixing from true signed L² contraction, with the
one costly pointwise conversion paid only at the last read. -/
theorem forest_kernel_power_point_abs (H : Finset X) (Q : X→X→ℝ) (w f : X→ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hw : ∀ x ∈ H, 0 < w x)
    (hL2 : ∀ g : X→ℝ, (∑ x ∈ H,w x*(forestKernelApply H Q g x)^2) ≤
      δ*(∑ x ∈ H,w x*(g x)^2)) (k : ℕ) (x : X) :
    |forestKernelIterate H Q f (k+1) x| ≤
      Real.sqrt (∑ y ∈ H,Q x y ^ 2 / w y) *
        Real.sqrt (δ^k * (∑ y ∈ H,w y * f y ^ 2)) := by
  exact (forest_kernel_point_abs H Q w (forestKernelIterate H Q f k) x hw).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (forest_kernel_l2_iterate H Q w f δ hδ hL2 k))
      (Real.sqrt_nonneg _))

end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryTrueResidualForestSixthWalk
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestKernelCube (H : Finset X) (A : X→X→ℝ) : X→X→ℝ :=
  forestKernelMul H A (forestKernelMul H A A)

def forestFrobSq (H : Finset X) (A : X→X→ℝ) : ℝ := ∑ x ∈ H,∑ y ∈ H,(A x y)^2

theorem forest_kernel_apply_mul (H : Finset X) (A B : X→X→ℝ) (f : X→ℝ) (x : X) :
    forestKernelApply H (forestKernelMul H A B) f x =
      forestKernelApply H A (forestKernelApply H B f) x := by
  simp only [forestKernelApply,forestKernelMul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  exact sum_congr rfl (fun z hz=>by ring)

theorem forest_kernel_cube_apply (H : Finset X) (A : X→X→ℝ) (f : X→ℝ) (x : X) :
    forestKernelApply H (forestKernelCube H A) f x=forestKernelIterate H A f 3 x := by
  have h : forestKernelApply H (forestKernelMul H A A) f =
      forestKernelApply H A (forestKernelApply H A f) :=
    funext (forest_kernel_apply_mul H A A f)
  rw [forestKernelCube,forest_kernel_apply_mul,h]
  rfl

theorem forest_frob_bounds_sq (H : Finset X) (A : X→X→ℝ) (f : X→ℝ) :
    forestSq H (forestKernelApply H A f) ≤ forestFrobSq H A * forestSq H f := by
  unfold forestSq forestFrobSq forestKernelApply
  rw [sum_mul]
  exact sum_le_sum (fun x hx=>sum_mul_sq_le_sq_mul_sq H (A x) f)

theorem forest_uniform_zero_cube_center (H : Finset X) (A : X→X→ℝ) (f : X→ℝ)
    (C : ℝ) (hf : ∑ x ∈ H,f x=0) (x : X) :
    forestKernelIterate H A f 3 x=
      forestKernelApply H (fun x y=>forestKernelCube H A x y-C) f x := by
  rw [←forest_kernel_cube_apply]
  simp only [forestKernelApply, sub_mul,sum_sub_distrib,←mul_sum,hf,mul_zero,sub_zero]

/-- A sixth-power Frobenius bound on the centered three-walk kernel bounds
the original adjacency operator on constant-orthogonal inputs. -/
theorem forest_zero_mean_operator_of_cube (H : Finset X) (A : X→X→ℝ)
    (hA : ∀ x∈H,∀ y∈H,A x y=A y x) (f : X→ℝ) (hf : ∑ x ∈ H,f x=0)
    (C L : ℝ) (hF : forestFrobSq H (fun x y=>forestKernelCube H A x y-C)≤L^6) :
    forestSq H (forestKernelApply H A f) ≤ L^2*forestSq H f := by
  have hf0 : 0≤forestSq H f := sum_nonneg (fun _ _=>sq_nonneg _)
  have he : forestKernelIterate H A f 3 =
      forestKernelApply H (fun x y=>forestKernelCube H A x y-C) f :=
    funext (forest_uniform_zero_cube_center H A f C hf)
  have h3 := forest_symmetric_three_step_interp H A hA f
  rw [he] at h3
  have hv : 0≤forestSq H (forestKernelApply H A f) := sum_nonneg (fun _ _=>sq_nonneg _)
  apply (pow_le_pow_iff_left₀ hv (mul_nonneg (sq_nonneg L) hf0) (by decide : (3:ℕ)≠0)).mp
  refine h3.trans ?_
  calc
    _ ≤ (forestSq H f)^2*(forestFrobSq H (fun x y=>forestKernelCube H A x y-C)*forestSq H f) :=
      mul_le_mul_of_nonneg_left (forest_frob_bounds_sq H _ f) (sq_nonneg _)
    _ ≤ (forestSq H f)^2*(L^6*forestSq H f) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hf0) (sq_nonneg _)
    _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample

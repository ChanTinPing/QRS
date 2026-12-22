module

public import CriticalQueryTrueResidualForestSpectralCompression
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestSq (H : Finset X) (f : X→ℝ) : ℝ := ∑ x ∈ H,(f x)^2

def forestInner (H : Finset X) (f g : X→ℝ) : ℝ := ∑ x ∈ H,f x*g x

theorem forest_inner_symmetric_kernel (H : Finset X) (A : X→X→ℝ)
    (hA : ∀ x∈H,∀ y∈H,A x y=A y x) (f g : X→ℝ) :
    forestInner H (forestKernelApply H A f) g = forestInner H f (forestKernelApply H A g) := by
  unfold forestInner forestKernelApply
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [hA y hy x hx]
  ring

theorem forest_inner_square (H : Finset X) (f g : X→ℝ) :
    (forestInner H f g)^2 ≤ forestSq H f * forestSq H g :=
  sum_mul_sq_le_sq_mul_sq H f g

theorem forest_inner_same (H : Finset X) (f : X→ℝ) :
    forestInner H f f=forestSq H f := by simp only [forestInner,forestSq,pow_two]

/-- Deterministic sixth-moment interpolation without an eigenbasis.
For a symmetric operator, cubing the one-step squared norm costs only
the square of the input norm and the exact three-step squared norm. -/
theorem forest_symmetric_three_step_interp (H : Finset X) (A : X→X→ℝ)
    (hA : ∀ x∈H,∀ y∈H,A x y=A y x) (f : X→ℝ) :
    (forestSq H (forestKernelApply H A f))^3 ≤
      (forestSq H f)^2*forestSq H (forestKernelIterate H A f 3) := by
  let L := forestKernelApply H A
  let u := forestSq H f
  let v := forestSq H (L f)
  let w := forestSq H (L (L f))
  let z := forestSq H (L (L (L f)))
  have hv : 0≤v := sum_nonneg (fun _ _=>sq_nonneg _)
  have hu : 0≤u := sum_nonneg (fun _ _=>sq_nonneg _)
  have hw : 0≤w := sum_nonneg (fun _ _=>sq_nonneg _)
  have hz : 0≤z := sum_nonneg (fun _ _=>sq_nonneg _)
  have h1 : v^2≤u*w := by
    have he : v=forestInner H f (L (L f)) :=
      (forest_inner_same H (L f)).symm.trans (forest_inner_symmetric_kernel H A hA f (L f))
    rw [he]
    exact forest_inner_square H f (L (L f))
  have h2 : w^2≤v*z := by
    have he : w=forestInner H (L f) (L (L (L f))) :=
      (forest_inner_same H (L (L f))).symm.trans (forest_inner_symmetric_kernel H A hA (L f) (L (L f)))
    rw [he]
    exact forest_inner_square H (L f) (L (L (L f)))
  change v^3≤u^2*z
  by_cases hv0 : v=0
  · simp only [hv0,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) hz
  have hp : 0<v := lt_of_le_of_ne hv (Ne.symm hv0)
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = (v^2)^2 := by ring
    _ ≤ (u*w)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
    _ = u^2*w^2 := by ring
    _ ≤ u^2*(v*z) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample

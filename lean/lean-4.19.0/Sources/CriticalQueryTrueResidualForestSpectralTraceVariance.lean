module

public import CriticalQueryTrueResidualForestSpectralProbability
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Sixth trace controls the cubic degree-square mean even without
a pointwise degree constraint. -/
theorem forest_sixth_at_least_degree_square_mean (H : Finset X) (A : X→X→ℝ)
    (hN : 0<(H.card:ℝ)) (hA : ∀ x∈H,∀ y∈H,A x y=A y x) :
    (forestUniformMean H (fun x=>(forestHostDegree H A x)^2))^3 ≤ forestClosedSixMass H A := by
  let n := (H.card:ℝ)
  let f : X→ℝ := fun _=>1
  let g := forestKernelApply H A f
  have hf : forestSq H f=n := by simp [f,forestSq,n,nsmul_eq_mul]
  have h3 := forest_symmetric_three_step_interp H A hA f
  have he : forestKernelIterate H A f 3=forestKernelApply H (forestKernelCube H A) f :=
    funext (fun x=>(forest_kernel_cube_apply H A f x).symm)
  rw [hf,he] at h3
  have h6 := forest_frob_bounds_sq H (forestKernelCube H A) f
  rw [hf,←forest_closed_six_is_frob H A hA] at h6
  have hh : forestSq H g=(∑ x∈H,(forestHostDegree H A x)^2) := by
    simp only [g,f,forestSq,forestKernelApply,forestHostDegree,mul_one]
  change (forestSq H g)^3≤_ at h3
  rw [hh] at h3
  have h := h3.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg n))
  unfold forestUniformMean
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos hN 3)).mpr
  exact h.trans_eq (by ring)

theorem forest_degree_quadratic_var_decomp (H : Finset X) (A : X→X→ℝ)
    (D : ℝ) (hN : 0<(H.card:ℝ))
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D) :
    forestUniformMean H (fun x=>(forestHostDegree H A x)^2) =
      D^2+forestUniformMean H (fun x=>(forestHostDegree H A x-D)^2) := by
  let n := (H.card:ℝ)
  have h : ∀ x,(forestHostDegree H A x-D)^2 =
      (forestHostDegree H A x)^2 - 2*D*forestHostDegree H A x +D^2 := fun x=>by ring
  simp only [forestUniformMean,h,sum_add_distrib,sum_sub_distrib,←mul_sum,hav,sum_const,nsmul_eq_mul]
  change _/n=D^2+_/n
  field_simp [hN.ne']
  ring

theorem forest_degree_var_mul_of_sixth (H : Finset X) (A : X→X→ℝ)
    (D : ℝ) (hN : 0<(H.card:ℝ))
    (hsym : ∀ x ∈ H, ∀ y ∈ H, A x y=A y x)
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D) :
    3*D^4*forestUniformMean H (fun x=>(forestHostDegree H A x-D)^2) ≤
      forestClosedSixMass H A-D^6 := by
  let v := forestUniformMean H (fun x=>(forestHostDegree H A x-D)^2)
  have hv : 0≤v := div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) hN.le
  have ht := forest_sixth_at_least_degree_square_mean H A hN hsym
  rw [forest_degree_quadratic_var_decomp H A D hN hav] at ht
  change (D^2+v)^3≤_ at ht
  change 3*D^4*v≤_
  nlinarith only [ht,pow_nonneg hv 3,mul_nonneg (sq_nonneg D) (sq_nonneg v)]

theorem forest_operator_of_trace (H : Finset X) (A : X→X→ℝ)
    (hsym : ∀ x ∈ H, ∀ y ∈ H, A x y=A y x)
    (L : ℝ) (hL : forestClosedSixMass H A≤L^6) (f : X→ℝ) :
    forestSq H (forestKernelApply H A f)≤L^2*forestSq H f := by
  have hf0 : 0≤forestSq H f := sum_nonneg (fun _ _=>sq_nonneg _)
  have he : forestKernelIterate H A f 3 =
      forestKernelApply H (forestKernelCube H A) f :=
    funext (fun x=>(forest_kernel_cube_apply H A f x).symm)
  have h3 := forest_symmetric_three_step_interp H A hsym f
  rw [he] at h3
  have hv : 0≤forestSq H (forestKernelApply H A f) := sum_nonneg (fun _ _=>sq_nonneg _)
  apply (pow_le_pow_iff_left₀ hv (mul_nonneg (sq_nonneg L) hf0) (by decide : (3:ℕ)≠0)).mp
  refine h3.trans ?_
  calc
    _ ≤ (forestSq H f)^2*(forestFrobSq H (forestKernelCube H A)*forestSq H f) :=
      mul_le_mul_of_nonneg_left (forest_frob_bounds_sq H _ f) (sq_nonneg _)
    _ ≤ (forestSq H f)^2*(L^6*forestSq H f) := by
      rw [←forest_closed_six_is_frob H A hsym]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hf0) (sq_nonneg _)
    _ = _ := by ring
end
end JSP960.CriticalQuery.FixedSample

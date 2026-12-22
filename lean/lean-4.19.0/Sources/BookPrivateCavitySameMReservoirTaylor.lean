module

public import BookPrivateCavitySameMReservoirSizeIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
open Set

theorem real_complex_taylor_two (g d1 d2 d3 : ℝ→ℂ) (s M : ℝ) (hs : 0≤s) (hM : 0≤M)
    (h1 : ∀ θ∈Icc 0 s,HasDerivAt g (d1 θ) θ)
    (h2 : ∀ θ∈Icc 0 s,HasDerivAt d1 (d2 θ) θ)
    (h3 : ∀ θ∈Icc 0 s,HasDerivAt d2 (d3 θ) θ)
    (hbound : ∀ θ∈Icc 0 s,‖d3 θ‖≤M) :
    ‖g s-g 0-(s:ℂ)*d1 0-(s:ℂ)^2/2*d2 0‖≤M*s^3 := by
  have hz : (0:ℝ)∈Icc 0 s := ⟨le_rfl,hs⟩
  have hS : s∈Icc 0 s := ⟨hs,le_rfl⟩
  have h2bound (θ : ℝ) (hθ : θ∈Icc 0 s) : ‖d2 θ-d2 0‖≤M*s := by
    have h := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (h3 x hx).differentiableAt)
      (fun x hx => by rw [(h3 x hx).deriv]; exact hbound x hx) hz hθ
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hθ.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hθ.2 hM)
  let r1 (θ : ℝ) := d1 θ-d1 0-(θ:ℂ)*d2 0
  have hr1 (θ : ℝ) (hθ : θ∈Icc 0 s) : HasDerivAt r1 (d2 θ-d2 0) θ := by
    have hid : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 θ := (hasDerivAt_id (θ:ℂ)).comp_ofReal
    simpa [r1] using! ((h2 θ hθ).sub (hasDerivAt_const θ (d1 0))).sub (hid.mul_const (d2 0))
  have h1bound (θ : ℝ) (hθ : θ∈Icc 0 s) : ‖r1 θ‖≤M*s^2 := by
    have h := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hr1 x hx).differentiableAt)
      (fun x hx => by rw [(hr1 x hx).deriv]; exact h2bound x hx) hz hθ
    have hrz : r1 0=0 := by simp [r1]
    rw [hrz,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hθ.1] at h
    have h' := mul_le_mul_of_nonneg_left hθ.2 (mul_nonneg hM hs)
    nlinarith only [h,h']
  let r0 (θ : ℝ) := g θ-g 0-(θ:ℂ)*d1 0-(θ:ℂ)^2/2*d2 0
  have hr0 (θ : ℝ) (hθ : θ∈Icc 0 s) : HasDerivAt r0 (r1 θ) θ := by
    have hid : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 θ := (hasDerivAt_id (θ:ℂ)).comp_ofReal
    have hp : HasDerivAt (fun x : ℝ => (x:ℂ)^2/2*d2 0) ((θ:ℂ)*d2 0) θ := by
      convert ((hid.mul hid).div_const 2).mul_const (d2 0) using 1
      norm_num [pow_two]
      ring
    simpa [r0,r1] using! (((h1 θ hθ).sub (hasDerivAt_const θ (g 0))).sub (hid.mul_const (d1 0))).sub hp
  have h := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hr0 x hx).differentiableAt)
    (fun x hx => by rw [(hr0 x hx).deriv]; exact h1bound x hx) hz hS
  have hrz : r0 0=0 := by simp [r0]
  rw [hrz,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs] at h
  change ‖r0 s‖≤_
  nlinarith only [h]

end JSP960.BookPrivateCavity.SameM.Reservoir

module

public import CriticalQueryTrueResidualForestTiltedCauchy
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestWeightedPair (H : Finset X) (w : X→ℝ) (P : X→X→ℝ) (f g : X→ℝ) : ℝ :=
  forestExpect H w (fun x=>f x*forestKernelApply H P g x)

theorem forest_weighted_pair_split (H : Finset X) (w : X→ℝ) (P : X→X→ℝ) (f g : X→ℝ) :
    forestWeightedPair H w P f g =
      forestWeightedPair H w (fun x y=>P x y-w y) f g+
        forestExpect H w f*forestExpect H w g := by
  unfold forestWeightedPair forestExpect forestKernelApply
  have h : ∀ x, (∑ y ∈ H,P x y*g y) = (∑ y ∈ H,(P x y-w y)*g y)+(∑ y ∈ H,w y*g y) := by
    intro x
    simp only [sub_mul,sum_sub_distrib,sub_add_cancel]
  simp only [h,mul_add,sum_add_distrib]
  congr 1
  rw [sum_mul]
  exact sum_congr rfl (fun x hx=>by ring)

theorem forest_weighted_pair_bound (H : Finset X) (w : X→ℝ) (R : X→X→ℝ) (f g : X→ℝ)
    (ω : ℝ) (hw : ∀ x ∈ H,0≤w x)
    (hOp : ∀ g : X→ℝ,forestL2 H w (forestKernelApply H R g)≤ω*forestL2 H w g) :
    |forestWeightedPair H w R f g|≤ω*forestL2 H w f*forestL2 H w g := by
  refine (forest_expect_cauchy H w f (forestKernelApply H R g) hw).trans ?_
  exact (mul_le_mul_of_nonneg_left (hOp g) (show 0≤forestL2 H w f from Real.sqrt_nonneg _)).trans_eq (by ring)

theorem forest_tilt_pullback_mean_bound (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (f a : X→ℝ) (ω : ℝ) (hω : 0≤ω) (hw : ∀ x∈H,0≤w x)
    (hOp : ∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g)
    (haMean : 1/2≤forestExpect H w a) (haL2 : forestL2 H w a≤2)
    (hf0 : forestWeightedPair H w P f a=0) :
    |forestExpect H w f|≤4*ω*forestL2 H w f := by
  have hE := forest_weighted_pair_split H w P f a
  rw [hf0] at hE
  have hProd : forestExpect H w f*forestExpect H w a =
      -forestWeightedPair H w (fun x y=>P x y-w y) f a := by linarith only [hE]
  have he := congrArg abs hProd
  rw [abs_mul,abs_of_nonneg (by linarith only [haMean] : 0≤forestExpect H w a),abs_neg] at he
  have hB := forest_weighted_pair_bound H w (fun x y=>P x y-w y) f a ω hw hOp
  have hF : 0≤ω*forestL2 H w f := mul_nonneg hω (Real.sqrt_nonneg _)
  have h0 := mul_le_mul_of_nonneg_left haMean (abs_nonneg (forestExpect H w f))
  have h1 := hB.trans (mul_le_mul_of_nonneg_left haL2 hF)
  linarith only [he,h0,h1]

/-- Signed pair response under separate endpoint tilts. The two ordinary
constant-mode means are suppressed using the *actual tilted* centering,
which is needed before passing along a marked path. -/
theorem forest_tilted_pair_signed (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (A C u v : X→ℝ) (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1)
    (hw : ∀ x∈H,0≤w x)
    (hOp : ∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g)
    (hAmean : 1/2≤forestExpect H w A) (hCmean : 1/2≤forestExpect H w C)
    (hAL2 : forestL2 H w A≤2) (hCL2 : forestL2 H w C≤2)
    (hu : forestWeightedPair H w P (fun x=>A x*u x) C=0)
    (hv : forestWeightedPair H w P (fun x=>C x*v x) A=0) :
    |forestWeightedPair H w P (fun x=>A x*u x) (fun x=>C x*v x)|≤
      17*ω*forestL2 H w (fun x=>A x*u x)*forestL2 H w (fun x=>C x*v x) := by
  let f := fun x=>A x*u x
  let g := fun x=>C x*v x
  have hf := forest_tilt_pullback_mean_bound H w P f C ω hω hw hOp hCmean hCL2 hu
  have hg := forest_tilt_pullback_mean_bound H w P g A ω hω hw hOp hAmean hAL2 hv
  have hR := forest_weighted_pair_bound H w (fun x y=>P x y-w y) f g ω hw hOp
  change |forestWeightedPair H w P f g|≤_
  rw [forest_weighted_pair_split]
  refine (abs_add_le _ _).trans ?_
  let F := forestL2 H w f
  let G := forestL2 H w g
  change _ ≤ 17*ω*F*G
  have hF0 : 0≤F := Real.sqrt_nonneg _
  have hFG : 0≤F*G := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right hω1 (mul_nonneg hω hFG)
  calc
    _ ≤ ω*F*G+(4*ω*F)*(4*ω*G) := by
      apply add_le_add hR
      rw [abs_mul]
      exact mul_le_mul hf hg (abs_nonneg _) (by positivity : 0≤4*ω*F)
    _ ≤ _ := by nlinarith only [h₂]

end
end JSP960.CriticalQuery.FixedSample

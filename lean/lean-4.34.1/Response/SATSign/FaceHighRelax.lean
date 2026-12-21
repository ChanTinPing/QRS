module

public import Response.SATSign.FaceHighUniformArm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (UnitInterval Law)
open Response.SAT

theorem highBluePsi_asIntegral (θ : ℝ) :
    highBluePsi θ=∫ x in (0:ℝ)..1,Real.exp (-θ*x) := by
  by_cases h : θ=0
  · simp [highBluePsi,h]
  unfold highBluePsi
  rw [ite_eq_right h,intervalIntegral.integral_comp_mul_left (f:=Real.exp) (neg_ne_zero.2 h)]
  simp only [mul_zero,mul_one,integral_exp,Real.exp_zero]
  rw [inv_neg]
  ring

theorem highBluePsi_antitone : Antitone highBluePsi := by
  intro x y h
  rw [highBluePsi_asIntegral,highBluePsi_asIntegral]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  intro z hz
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h) hz.1)

theorem highBlueHit_eq (d : ℝ) (Γ : ChannelLaw) (j : ℕ) :
    highBluePoissonHit d Γ j=highBluePsi (highBlueR d Γ j 0)*highBlueR d Γ j 0 := by
  unfold highBluePoissonHit highBluePsi
  by_cases h : highBlueR d Γ j 0=0
  · simp [h]
  rw [ite_eq_right h,div_mul_cancel₀ _ h]

noncomputable def highBlueMomentGap (Γ : ChannelLaw) (j t : ℕ) : ℝ :=
  mixed Γ j t^2-mixed Γ (j+1) t^2

theorem highBlueMomentGap_nonneg (Γ : ChannelLaw) (j t : ℕ) :
    0≤highBlueMomentGap Γ j t := by
  have h := highBlueR_nonneg (d:=1) zero_le_one Γ j t
  simpa only [highBlueR_mixed,one_mul,highBlueMomentGap] using h

/-- Each down-rounded coefficient is a price on the same true moment
difference. In particular no high-band certificate may simply replace an
unknown prior with the selected centre law without paying this bound. -/
theorem highBlue_lower_weights {d : ℝ} (hd : 0≤d)
    (Γ : ChannelLaw) (P : Law) (j T : ℕ) {H u v : ℝ} (hH : 0≤H)
    (hu : highBlueR d Γ j 0≤u) (hv : highBlueTheta d Γ j≤v)
    (w : ℕ→ℝ) (hW₀ : w 0≤d*H*highBluePsi u)
    (hW : ∀ t∈range T,w (t+1)≤d*Real.exp (-u)*highBluePsi v*highPriorCoefficient P P (t+1)) :
    w 0*highBlueMomentGap Γ j 0+
        (∑ t∈range T,w (t+1)*highBlueMomentGap Γ j (t+1))≤
      H*highBluePoissonHit d Γ j+highBlueFiniteDelta d Γ P j T := by
  have h₀ := mul_le_mul_of_nonneg_right hW₀ (highBlueMomentGap_nonneg Γ j 0)
  have hP := mul_le_mul_of_nonneg_left (highBluePsi_antitone hu)
    (mul_nonneg hH (highBlueR_nonneg hd Γ j 0))
  have hZ : highBlueR d Γ j 0=d*highBlueMomentGap Γ j 0 := highBlueR_mixed d Γ j 0
  have hFirst : w 0*highBlueMomentGap Γ j 0≤H*highBluePoissonHit d Γ j := by
    rw [highBlueHit_eq]
    rw [hZ] at hP ⊢
    nlinarith only [h₀,hP]
  have hC : Real.exp (-u)*highBluePsi v≤
      Real.exp (-highBlueR d Γ j 0)*highBluePsi (highBlueTheta d Γ j) :=
    mul_le_mul (Real.exp_le_exp.2 (neg_le_neg hu)) (highBluePsi_antitone hv)
      (highBluePsi_nonneg _) (Real.exp_nonneg _)
  refine add_le_add hFirst ?_
  unfold highBlueFiniteDelta
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht=>?_
  have hK := highPriorCoefficient_nonneg P P (t+1)
  have H₁ := mul_le_mul_of_nonneg_right (hW t ht) (highBlueMomentGap_nonneg Γ j (t+1))
  have H₂ := mul_le_mul_of_nonneg_right hC (mul_nonneg hK (highBlueR_nonneg hd Γ j (t+1)))
  have hR : highBlueR d Γ j (t+1)=d*highBlueMomentGap Γ j (t+1) := highBlueR_mixed d Γ j (t+1)
  rw [hR] at H₂ ⊢
  nlinarith only [H₁,H₂]

theorem highBlue_pLower {d : ℝ} {Γ : ChannelLaw} {j : ℕ} {x : ℝ}
    (h : x≤highBlueR d Γ j 0) :
    1-Real.exp (-x)≤highBluePoissonHit d Γ j :=
  sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg h)) _

end Response.SATSign

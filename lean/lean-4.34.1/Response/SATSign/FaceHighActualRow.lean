module

public import Response.SATSign.FaceHighCalibrated
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (UnitInterval Law)
open Response.SAT

/-- First (coordinatewise) common-warning bound on the real prior/posterior
arm. It follows independently in every column, without any stationarity. -/
theorem highBlue_actualRow (j t : ℕ) {Γ : ChannelLaw} {d : ℝ} (hd : 0≤d)
    (hP : 0<highWMoment (pushPair avoid_cont Γ Γ) 0)
    (h₁ : 0<highWMoment (highRetainedMark j (pushPair avoid_cont Γ Γ)) 0)
    (h₂ : 0<highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0) :
    let ρ := d*highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0
    (1-Real.exp (-ρ))*highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior 0 t≤
      highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior j t := by
  let g (u : UnitInterval) := (1-u.val)^t
  have hg : Measurable g := by unfold g; fun_prop
  have hn (u : UnitInterval) : 0≤g u := pow_nonneg (sub_nonneg.2 u.property.2) _
  have hdecr : Antitone g := by
    intro u v h
    exact pow_le_pow_left₀ (sub_nonneg.2 v.property.2) (sub_le_sub_left (show u.val≤v.val from h) (1:ℝ)) _
  have hC (u : UnitInterval) : ‖g u‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn u)]
    exact pow_le_one₀ (sub_nonneg.2 u.property.2) (sub_le_self _ u.property.1)
  obtain ⟨hGain,hRead⟩ := highBlue_commonRead j (pushPair avoid_cont Γ Γ) hd hP h₁ h₂ g hg hn hdecr hC
  dsimp only
  rw [highWeighted_actual_arm] at hRead
  simp only [highWarningRow,highArmPosterior,highArmPrior,pow_zero,mul_one]
  exact (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (sub_nonneg.2 hGain))).trans hRead

end Response.SATSign

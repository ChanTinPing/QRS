module

public import Response.SATSign.FaceHighMarkRegular
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def highBlueR (d : ℝ) (Γ : ChannelLaw) (j t : ℕ) : ℝ :=
  d*(∫ u:Input,u.2.val*(1-u.2.val)^j*(1-u.1.val)^t
    ∂(pushPair avoid_cont Γ Γ).toMeasure)

noncomputable def highBlueTheta (d : ℝ) (Γ : ChannelLaw) (j : ℕ) : ℝ :=
  d*(∫ u:Input,u.2.val*(1-u.2.val)^j*(invValue u.1-1)
    ∂(pushPair avoid_cont Γ Γ).toMeasure)

noncomputable def highBluePoissonHit (d : ℝ) (Γ : ChannelLaw) (j : ℕ) : ℝ :=
  1-Real.exp (-highBlueR d Γ j 0)

noncomputable def highBlueFiniteDelta (d : ℝ) (Γ : ChannelLaw) (prior : Law) (j T : ℕ) : ℝ :=
  Real.exp (-highBlueR d Γ j 0)*highBluePsi (highBlueTheta d Γ j)*
    ∑ t∈range T,highPriorCoefficient prior prior (t+1)*highBlueR d Γ j (t+1)

theorem highBlueR_nonneg {d : ℝ} (hd : 0≤d) (Γ : ChannelLaw) (j t : ℕ) :
    0≤highBlueR d Γ j t :=
  mul_nonneg hd (integral_nonneg fun u=>mul_nonneg
    (mul_nonneg u.2.property.1 (pow_nonneg (sub_nonneg.2 u.2.property.2) _))
    (pow_nonneg (sub_nonneg.2 u.1.property.2) _))

theorem highBlueR_zero {d : ℝ} (Γ : ChannelLaw) (j : ℕ) :
    highBlueR d Γ j 0=d*highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0 := by
  simpa only [highBlueR,highWMoment,pow_zero,mul_one] using
    congrArg (d*·) ((highBlueMark_test (pushPair avoid_cont Γ Γ) j (measurable_const (a:=(1:ℝ)))).symm)

theorem highBlueR_col {d : ℝ} (Γ : ChannelLaw) (j t : ℕ)
    (h₂ : 0<highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0) :
    highBlueR d Γ j t=highBlueR d Γ j 0*
      ∫ s,(1-s.val)^t ∂(highTiltScalar _ h₂).toMeasure := by
  rw [highBlueR_zero,highTilt_test _ h₂ (by fun_prop),highBlueMark_test (pushPair avoid_cont Γ Γ) j (g:=fun s=>(1-s.val)^t) (by fun_prop)]
  unfold highBlueR
  field_simp [h₂.ne']

theorem highBlueTheta_col {prior : Law} {d : ℝ} (Γ : ChannelLaw) (j : ℕ)
    (hr : Regular prior) (hCal : Calibrated prior Γ)
    (h₂ : 0<highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0) :
    highBlueTheta d Γ j=highBlueR d Γ j 0*
      ((∫ s,invValue s ∂(highTiltScalar _ h₂).toMeasure)-1) := by
  let P := highBlueMark j (pushPair avoid_cont Γ Γ)
  have h := highBluePrior_controls hr hCal j
  change Integrable (fun u:Input=>invValue u.1) P.toMeasure ∧ _ at h
  have hi : Integrable (fun u:Input=>u.2.val*invValue u.1) P.toMeasure := by
    apply h.1.mono' ((measurable_subtypeVal.comp measurable_snd).mul
      (invValue_meas.comp measurable_fst)).aestronglyMeasurable
    filter_upwards [] with u
    change ‖u.2.val*invValue u.1‖ ≤ invValue u.1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg u.2.property.1 (invValue_nonneg _))]
    exact mul_le_of_le_one_left (invValue_nonneg _) u.2.property.2
  have hA : Integrable (fun u:Input=>u.2.val) P.toMeasure := compact_int (by fun_prop)
  have he : (∫ u:Input,u.2.val ∂P.toMeasure)=highWMoment P 0 := by simp [highWMoment]
  have hG : Measurable (fun x:UnitInterval=>invValue x-1) := invValue_meas.sub measurable_const
  have hmark := highBlueMark_test (pushPair avoid_cont Γ Γ) j hG
  change (∫ u:Input,u.2.val*(invValue u.1-1) ∂P.toMeasure)=_ at hmark
  rw [show (fun u:Input=>u.2.val*(invValue u.1-1))=(fun u=>u.2.val*invValue u.1-u.2.val) by funext; ring,
    integral_sub hi hA,he] at hmark
  rw [highBlueR_zero,highTilt_test _ h₂ invValue_meas]
  unfold highBlueTheta
  rw [← hmark]
  field_simp [h₂.ne'] <;> rfl

/-- If no blue mark has positive weight, every one of its nonnegative
readouts is zero; no auxiliary law needs to be chosen or divided by. -/
theorem highBlueR_zeroMass {d : ℝ} (Γ : ChannelLaw) (j t : ℕ)
    (h₂ : highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0=0) :
    highBlueR d Γ j t=0 := by
  let B := highBlueMark j (pushPair avoid_cont Γ Γ)
  have hz : (∫ u:Input,u.2.val ∂B.toMeasure)=0 := by simpa [B,highWMoment] using h₂
  have hae := (integral_eq_zero_iff_of_nonneg (fun u:Input=>u.2.property.1)
    (compact_int (P:=B.toMeasure) (v:=fun u:Input=>u.2.val) (by fun_prop))).1 hz
  unfold highBlueR
  rw [← highBlueMark_test (pushPair avoid_cont Γ Γ) j (g:=fun s=>(1-s.val)^t) (by fun_prop)]
  have H : (∫ u:Input,u.2.val*(1-u.1.val)^t ∂B.toMeasure)=0 := by
    refine (integral_congr_ae (g:=fun _=>(0:ℝ)) ?_).trans (by simp)
    filter_upwards [hae] with u hu
    simp [hu]
  change d*(∫ u:Input,u.2.val*(1-u.1.val)^t ∂B.toMeasure)=0
  rw [H,mul_zero]

theorem highBluePsi_nonneg (θ : ℝ) : 0≤highBluePsi θ := by
  unfold highBluePsi
  split_ifs with h
  · norm_num
  by_cases ht : 0≤θ
  · exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))) ht
  · have hp : 0 < -θ := neg_pos.2 (lt_of_not_ge ht)
    rw [show (1-Real.exp (-θ))/θ=(Real.exp (-θ)-1)/(-θ) by
      rw [div_neg,← neg_div]; congr 1; ring]
    exact div_nonneg (sub_nonneg.2 (Real.one_le_exp_iff.2 hp.le)) hp.le

theorem highBluePoissonHit_nonneg {d : ℝ} (hd : 0≤d) (Γ : ChannelLaw) (j : ℕ) :
    0≤highBluePoissonHit d Γ j :=
  sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (highBlueR_nonneg hd Γ j 0)))

theorem highBlueFiniteDelta_nonneg {d : ℝ} (hd : 0≤d) (Γ : ChannelLaw) (prior : Law) (j T : ℕ) :
    0≤highBlueFiniteDelta d Γ prior j T :=
  mul_nonneg (mul_nonneg (Real.exp_nonneg _) (highBluePsi_nonneg _)) <|
    sum_nonneg fun _ _=>mul_nonneg (highPriorCoefficient_nonneg _ _ _) (highBlueR_nonneg hd Γ _ _)

/-- Common-warning pressure, including the zero-mass case, written only
in terms of raw integrals of the original channel and its true prior. -/
theorem highBlue_pressureRows {prior : Law} {Γ : ChannelLaw} {d : ℝ}
    (hr : Regular prior) (hCal : Calibrated prior Γ) (hd : 0≤d)
    {j : ℕ} (hj : 0<j) (T : ℕ) :
    let row := highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior
    let p := highBluePoissonHit d Γ j
    (∀ t,p*row 0 t≤row j t) ∧
      highBlueFiniteDelta d Γ (armPrior d prior) j T≤∑' t,(row j t-p*row 0 t)*row 0 t := by
  let P := pushPair avoid_cont Γ Γ
  let M := highWMoment (highBlueMark j P) 0
  have hm : 0≤M := highBlue_mass_nn P j
  have hp := highFull_mass_pos hr hCal
  have h₁ := highRetained_mass_pos P hj hp
  rcases hm.eq_or_lt with hzero|h₂
  · have hz (t : ℕ) := highBlueR_zeroMass (d:=d) Γ j t hzero.symm
    have hit : highBluePoissonHit d Γ j=0 := by simp [highBluePoissonHit,hz]
    have delta : highBlueFiniteDelta d Γ (armPrior d prior) j T=0 := by simp [highBlueFiniteDelta,hz]
    dsimp only
    rw [hit,delta]
    have hrw (s t : ℕ) : 0≤highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior s t := by
      unfold highWarningRow highArmPosterior highArmPrior
      exact integral_nonneg fun u=>mul_nonneg
        (mul_nonneg u.2.property.1 (pow_nonneg (sub_nonneg.2 u.2.property.2) _))
        (pow_nonneg (sub_nonneg.2 u.1.property.2) _)
    simp only [zero_mul,sub_zero]
    exact ⟨hrw j,tsum_nonneg fun t=>mul_nonneg (hrw j t) (hrw 0 t)⟩
  · have hi := highBluePrior_controls hr hCal j
    have hB := highTilt_priorControls (highBlueMark j P) h₂ hi.1 hi.2
    constructor
    · intro t
      unfold highBluePoissonHit
      rw [highBlueR_zero]
      exact highBlue_actualRow j t hd hp h₁ h₂
    · have H := highBlue_actualExcess j T hd (hCal.arm d) (positive_arm hr d) hp h₁ h₂ hB.1 hB.2
      dsimp only at H
      unfold highBlueFiniteDelta highBluePoissonHit
      rw [highBlueTheta_col Γ j hr hCal h₂]
      let B := highTiltScalar (highBlueMark j P) h₂
      have hS : (∑ t∈range T,highPriorCoefficient (armPrior d prior) (armPrior d prior) (t+1)*
          highBlueR d Γ j (t+1))=
          ∑ t∈range T,highPriorCoefficient (armPrior d prior) (armPrior d prior) (t+1)*
            (highBlueR d Γ j 0*(∫ s,(1-s.val)^(t+1) ∂B.toMeasure)) :=
        sum_congr rfl fun t _=>congrArg (_*·) (highBlueR_col Γ j (t+1) h₂)
      rw [hS,highBlueR_zero]
      exact H

end Response.SATSign

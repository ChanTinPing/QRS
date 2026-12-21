module

public import Response.SATSign.FaceHighActualPrice
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

set_option maxHeartbeats 600000 in
theorem highAverageOpp_readback (P : ChannelLaw) (Q : Law) (j : ℕ) {p : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (hQ : ∀ᵐ b ∂Q.toMeasure,0<b.val) (hCal : Calibrated Q P)
    (hrow : ∀ t,p*highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t≤
      highWarningRow P.toMeasure highArmPosterior highArmPrior j t) :
    HasSum (fun t=>(highWarningRow P.toMeasure highArmPosterior highArmPrior j t-
      p*highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t)*
      highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t)
      (∫ u:Input,highBlueResidual j p u*highAverageOpp Q u.1 ∂P.toMeasure) := by
  have hcal (t : ℕ) :
      highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t=
      ∫ b:UnitInterval,b.val*(1-b.val)^t ∂Q.toMeasure := by
    simpa only [highWarningRow,highArmPosterior,highArmPrior,pow_zero,mul_one] using
      (highCalibrated_weighted_projection hCal (by fun_prop : Measurable (fun b:UnitInterval=>(1-b.val)^t)))
  have H := highBlue_overlap_readback P Q j hp hQ hcal hrow
  let f (u : Input×UnitInterval) := highBlueResidual j p u.1*highOppRead u.2 u.1.1
  have hM : Measurable f := (show Measurable (fun u:Input×UnitInterval=>highBlueResidual j p u.1) by
    unfold highBlueResidual; fun_prop).mul
      (highOppJoint_meas.comp ((measurable_fst.fst).prodMk measurable_snd))
  have hF (u : Input×UnitInterval) : ‖f u‖≤1 := by
    have hQ' : 1-u.1.2.val∈Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.2 u.1.2.property.2,sub_le_self _ u.1.2.property.1⟩
    have hA' : |(1-u.1.2.val)^j-p|≤1 := abs_le.2 ⟨by
      linarith only [pow_nonneg hQ'.1 j,hp.2],by
      linarith only [pow_le_one₀ hQ'.1 hQ'.2 (n:=j),hp.1]⟩
    unfold f highBlueResidual
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg u.1.2.property.1,abs_of_nonneg (highOppRead_nonneg _ _)]
    exact (mul_le_of_le_one_right (mul_nonneg u.1.2.property.1 (abs_nonneg _)) (highOppRead_le_one _ _)).trans
      ((mul_le_of_le_one_right u.1.2.property.1 hA').trans u.1.2.property.2)
  have hI : Integrable f (P.toMeasure.prod Q.toMeasure) :=
    Integrable.of_bound hM.aestronglyMeasurable 1 (Eventually.of_forall hF)
  have he : (∫ u,f u ∂P.toMeasure.prod Q.toMeasure)=
      ∫ u:Input,highBlueResidual j p u*highAverageOpp Q u.1 ∂P.toMeasure := by
    rw [integral_prod _ hI]
    apply integral_congr_ae
    filter_upwards [] with a
    change (∫ b,highBlueResidual j p a*highOppRead b a.1 ∂Q.toMeasure)=_
    rw [integral_const_mul]
    rfl
  change HasSum _ (∫ u,f u ∂P.toMeasure.prod Q.toMeasure) at H
  rwa [he] at H

/-- Version of the overlap estimate ready to enter the true stationary
cut. No surrogate atom, vector-size cut, or numerical bound is used. -/
theorem highBlue_actualExcess (j T : ℕ) {prior : Law} {Γ : ChannelLaw} {d : ℝ}
    (hd : 0≤d) (hCal : Calibrated prior (armPair d Γ))
    (hPriorPos : ∀ᵐ b ∂prior.toMeasure,0<b.val)
    (hP : 0<highWMoment (pushPair avoid_cont Γ Γ) 0)
    (h₁ : 0<highWMoment (highRetainedMark j (pushPair avoid_cont Γ Γ)) 0)
    (h₂ : 0<highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0)
    (hInv : Integrable invValue (highTiltScalar _ h₂).toMeasure)
    (hPos : ∀ᵐ s ∂(highTiltScalar _ h₂).toMeasure,0<s.val) :
    let P := pushPair avoid_cont Γ Γ
    let B := highTiltScalar (highBlueMark j P) h₂
    let ρ := d*highWMoment (highBlueMark j P) 0
    let θ := ρ*((∫ x,invValue x ∂B.toMeasure)-1)
    let p := 1-Real.exp (-ρ)
    let row := highWarningRow (armPair d Γ).toMeasure highArmPosterior highArmPrior
    Real.exp (-ρ)*highBluePsi θ*
      (∑ t∈range T,highPriorCoefficient prior prior (t+1)*
        (ρ*(∫ s,(1-s.val)^(t+1) ∂B.toMeasure))) ≤
      ∑' t,(row j t-p*row 0 t)*row 0 t := by
  let ρ := d*highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0
  let p := 1-Real.exp (-ρ)
  have hp : p∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hd h₂.le))),
      sub_le_self _ (Real.exp_nonneg _)⟩
  have hrow (t : ℕ) := highBlue_actualRow j t hd hP h₁ h₂ (Γ:=Γ)
  have H := highAverageOpp_readback (armPair d Γ) prior j hp hPriorPos hCal hrow
  dsimp only
  rw [H.tsum_eq]
  exact highBlue_actualPrice j T hd hCal hP h₁ h₂ hInv hPos

end Response.SATSign

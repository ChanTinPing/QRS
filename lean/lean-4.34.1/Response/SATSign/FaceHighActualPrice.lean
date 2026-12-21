module

public import Response.SATSign.FaceHighPriorCoeff
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

/-- Integrate the finite coefficient readout in the same calibrated
blue-mark law that appears in the exact gained mass. -/
theorem highPriorWeightedResponse (F B prior Q : Law) {c : ℝ}
    (hF : ∀ g : UnitInterval→ℝ,Measurable g→
      c*(∫ a,g a ∂F.toMeasure)=∫ a,a.val*g a ∂prior.toMeasure) (T : ℕ) :
    (∑ t∈range T,highPriorCoefficient prior Q (t+1)*
        (∫ s,(1-s.val)^(t+1) ∂B.toMeasure))≤
      c*highBlueResponse (highAverageOpp Q) F B := by
  let f (u : Input) := highBlueReply (highAverageOpp Q) u
  have hf : Measurable f := highAverageOpp_insert_meas Q
  have hI : Integrable f (independent F B) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall (highAverageOpp_insert_bdd Q))
  have hFub : c*highBlueResponse (highAverageOpp Q) F B=
      ∫ s,c*(∫ a,f (a,s) ∂F.toMeasure) ∂B.toMeasure := by
    change c*(∫ u,f u ∂F.toMeasure.prod B.toMeasure)=_
    rw [integral_prod_symm _ hI,integral_const_mul]
  let G (t : ℕ) (s : UnitInterval) := highPriorCoefficient prior Q (t+1)*(1-s.val)^(t+1)
  have hG (t : ℕ) : Integrable (G t) B.toMeasure := compact_int (by unfold G; fun_prop)
  have hL : (∑ t∈range T,highPriorCoefficient prior Q (t+1)*
        (∫ s,(1-s.val)^(t+1) ∂B.toMeasure))=∫ s,(∑ t∈range T,G t s) ∂B.toMeasure := by
    rw [integral_finsetSum _ (fun t _=>hG t)]
    simp only [G,integral_const_mul]
  rw [hL,hFub]
  refine integral_mono (integrable_finsetSum _ (fun t _=>hG t)) (hI.integral_prod_right.const_mul _) fun s=>?_
  rw [hF (fun a=>f (a,s)) (hf.comp (measurable_id.prodMk measurable_const))]
  exact highAverageOpp_coeffBound prior Q s T

/-- The common warning read on the actual channel arm contributes the
prior row times all retained finite blue coefficients, with the exact
omitted-arm inverse-survival price. -/
theorem highBlue_actualPrice (j T : ℕ) {prior Q : Law} {Γ : ChannelLaw} {d : ℝ}
    (hd : 0≤d) (hCal : Calibrated prior (armPair d Γ))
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
    Real.exp (-ρ)*highBluePsi θ*
      (∑ t∈range T,highPriorCoefficient prior Q (t+1)*
        (ρ*(∫ s,(1-s.val)^(t+1) ∂B.toMeasure))) ≤
      ∫ u:Input,highBlueResidual j p u*highAverageOpp Q u.1 ∂(armPair d Γ).toMeasure := by
  let P := pushPair avoid_cont Γ Γ
  let B := highTiltScalar (highBlueMark j P) h₂
  let c := Real.exp (d*(highWMoment P 0-1))
  let ρ := d*highWMoment (highBlueMark j P) 0
  let θ := ρ*((∫ x,invValue x ∂B.toMeasure)-1)
  let p := 1-Real.exp (-ρ)
  let F := highProductPoisson (d*highWMoment P 0) (highTiltScalar P hP)
  let N := highProductPoisson (d*highWMoment (highRetainedMark j P) 0) (highTiltScalar _ h₁)
  let g := highAverageOpp Q
  have hg : Measurable g := highAverageOpp_meas Q
  have hG : ∀ a,0≤g a := highAverageOpp_nonneg Q
  have hBD : ∀ a,‖g a‖≤1 := highAverageOpp_bdd Q
  have hDe : Antitone g := highAverageOpp_antitone Q
  have hρ : 0≤ρ := mul_nonneg hd h₂.le
  have hFG : F=pushScalar mult_cont N (highProductPoisson ρ B) := highBlue_poisson_split j P hd hP h₁ h₂
  have HPrice := highPriorWeightedResponse F B prior Q (c:=c)
    (by
      intro G hG
      have H := highBlue_weightedRead P hd hP G hG
      rw [highWeighted_actual_arm] at H
      exact H.symm.trans (highCalibrated_weighted_projection hCal hG)) T
  have Hgain := highBlue_gain hg hDe hBD N B hρ hInv hPos (highAverageOpp_omittedCost Q)
  change ρ*highBlueResponse g (pushScalar mult_cont N (highProductPoisson ρ B)) B*highBluePsi θ≤_ at Hgain
  rw [← hFG] at Hgain
  have hψ : 0≤highBluePsi θ := by
    unfold highBluePsi
    split_ifs with h
    · norm_num
    by_cases ht : 0≤θ
    · exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))) ht
    · have hp : θ<0 := lt_of_not_ge ht
      have hp' : 0 < -θ := neg_pos.2 hp
      rw [show (1-Real.exp (-θ))/θ=(Real.exp (-θ)-1)/(-θ) by
        rw [div_neg,← neg_div]; congr 1; ring]
      exact div_nonneg (sub_nonneg.2 (Real.one_le_exp_iff.2 hp'.le)) hp'.le
  have Hcut := (highBlue_commonRead j P hd hP h₁ h₂ g hg hG hDe hBD).2
  change _*(∫ u:Input,u.2.val*g u.1 ∂(highWeightedPoisson d (pushPair avoid_cont Γ Γ)).toMeasure)+_≤
    ∫ u:Input,u.2.val*(1-u.2.val)^j*g u.1 ∂(highWeightedPoisson d (pushPair avoid_cont Γ Γ)).toMeasure at Hcut
  rw [highWeighted_actual_arm] at Hcut
  let W := (armPair d Γ).toMeasure
  have hBase : Integrable (fun u:Input=>u.2.val*g u.1) W :=
    Integrable.of_bound ((measurable_subtypeVal.comp measurable_snd).mul (hg.comp measurable_fst)).aestronglyMeasurable 1
      (Eventually.of_forall fun u=>by
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg u.2.property.1]
        exact (mul_le_of_le_one_right u.2.property.1 (hBD _)).trans u.2.property.2)
  have hJ : Integrable (fun u:Input=>u.2.val*(1-u.2.val)^j*g u.1) W := by
    apply Integrable.of_bound (show Measurable (fun u:Input=>u.2.val*(1-u.2.val)^j*g u.1) by fun_prop).aestronglyMeasurable 1
    exact Eventually.of_forall fun u=>by
      have hs : 0≤u.2.val*(1-u.2.val)^j := mul_nonneg u.2.property.1 (pow_nonneg (sub_nonneg.2 u.2.property.2) _)
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hs]
      exact (mul_le_of_le_one_right hs (hBD _)).trans ((mul_le_of_le_one_right u.2.property.1
        (pow_le_one₀ (sub_nonneg.2 u.2.property.2) (sub_le_self _ u.2.property.1))).trans u.2.property.2)
  have hRead : (∫ u:Input,highBlueResidual j p u*g u.1 ∂W)=
      (∫ u:Input,u.2.val*(1-u.2.val)^j*g u.1 ∂W)-p*(∫ u:Input,u.2.val*g u.1 ∂W) := by
    rw [← integral_const_mul,← integral_sub hJ (hBase.const_mul p)]
    apply integral_congr_ae
    filter_upwards [] with u
    unfold highBlueResidual
    ring
  change _≤∫ u:Input,highBlueResidual j p u*g u.1 ∂W
  rw [hRead]
  have hc : 0≤c := Real.exp_nonneg _
  have he : 0≤Real.exp (-ρ) := Real.exp_nonneg _
  have H₁ := mul_le_mul_of_nonneg_left HPrice (mul_nonneg (mul_nonneg he hψ) hρ)
  have H₂ := mul_le_mul_of_nonneg_left Hgain (mul_nonneg hc he)
  have hL : (∑ t∈range T,highPriorCoefficient prior Q (t+1)*(ρ*(∫ s,(1-s.val)^(t+1) ∂B.toMeasure)))=
      ρ*(∑ t∈range T,highPriorCoefficient prior Q (t+1)*(∫ s,(1-s.val)^(t+1) ∂B.toMeasure)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  rw [hL]
  change p*(∫ u:Input,u.2.val*g u.1 ∂W)+c*Real.exp (-ρ)*
    ((∫ a,g a ∂F.toMeasure)-(∫ a,g a ∂N.toMeasure))≤_ at Hcut
  nlinarith only [H₁,H₂,Hcut]

end Response.SATSign

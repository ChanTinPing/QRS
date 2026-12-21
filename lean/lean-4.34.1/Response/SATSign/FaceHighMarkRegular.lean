module

public import Response.SATSign.FaceHighActualExcess
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

theorem highTilt_priorControls (P : ChannelLaw) (hm : 0<highWMoment P 0)
    (hInv : Integrable (fun u:Input=>invValue u.1) P.toMeasure)
    (hPos : ∀ᵐ u:Input ∂P.toMeasure,0<u.1.val) :
    Integrable invValue (highTiltScalar P hm).toMeasure ∧
      ∀ᵐ u ∂(highTiltScalar P hm).toMeasure,0<u.val := by
  let w (u : Input) := u.2.val/highWMoment P 0
  have hw : Measurable w := by unfold w; fun_prop
  let M := byWeight P.toMeasure w
  have hEq : (highTiltScalar P hm).toMeasure=M.map Prod.fst := rfl
  rw [hEq]
  constructor
  · apply (integrable_map_measure invValue_meas.aestronglyMeasurable measurable_fst.aemeasurable).2
    change Integrable (fun u:Input=>invValue u.1) (P.toMeasure.withDensity (fun u=>ENNReal.ofReal (w u)))
    apply (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).2
    apply (hInv.const_mul ((highWMoment P 0)⁻¹)).mono'
      ((hw.ennreal_ofReal.ennreal_toReal).mul (invValue_meas.comp measurable_fst)).aestronglyMeasurable
    filter_upwards [] with u
    have hn : 0≤w u := div_nonneg u.2.property.1 hm.le
    change ‖(ENNReal.ofReal (w u)).toReal*invValue u.1‖≤_
    rw [ENNReal.toReal_ofReal hn,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (invValue_nonneg _))]
    exact mul_le_mul_of_nonneg_right (by
      unfold w
      rw [← one_div]
      exact div_le_div_of_nonneg_right u.2.property.2 hm.le) (invValue_nonneg _)
  · apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_lt measurable_const measurable_subtypeVal)).2
    exact (withDensity_absolutelyContinuous P.toMeasure (fun u=>ENNReal.ofReal (w u))).ae_le hPos

theorem highBluePrior_controls {prior : Law} {Γ : ChannelLaw} (hr : Regular prior)
    (hCal : Calibrated prior Γ) (j : ℕ) :
    let Q := highBlueMark j (pushPair avoid_cont Γ Γ)
    Integrable (fun u:Input=>invValue u.1) Q.toMeasure ∧
      ∀ᵐ u:Input ∂Q.toMeasure,0<u.1.val := by
  let C := pushPair avoid_cont Γ Γ
  let P := pushScalar avoid_cont prior prior
  have hmap : C.toMeasure.map Prod.fst=P.toMeasure := (hCal.push hCal avoid_cont avoid_affine).fst
  have hI := (pairInv_push hr).1
  have hPos := positive_avoid hr
  change Integrable invValue P.toMeasure at hI
  change ∀ᵐ u ∂P.toMeasure,0<u.val at hPos
  rw [← hmap] at hI hPos
  have hB : (highBlueMark j C).toMeasure=C.toMeasure.map (highBluePart j) := rfl
  change Integrable (fun u:Input=>invValue u.1) (highBlueMark j C).toMeasure ∧
    ∀ᵐ u:Input ∂(highBlueMark j C).toMeasure,0<u.1.val
  rw [hB]
  constructor
  · apply (integrable_map_measure (invValue_meas.comp measurable_fst).aestronglyMeasurable
      (highBluePart_meas j).aemeasurable).2
    exact hI.comp_measurable measurable_fst
  · apply (ae_map_iff (highBluePart_meas j).aemeasurable
      (measurableSet_lt measurable_const (measurable_subtypeVal.comp measurable_fst))).2
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_lt measurable_const measurable_subtypeVal)).1 hPos

theorem highBlueMark_test (P : ChannelLaw) (j : ℕ) {g : UnitInterval→ℝ}
    (hg : Measurable g) :
    (∫ u:Input,u.2.val*g u.1 ∂(highBlueMark j P).toMeasure)=
      ∫ u:Input,u.2.val*(1-u.2.val)^j*g u.1 ∂P.toMeasure := by
  change (∫ u:Input,u.2.val*g u.1 ∂P.toMeasure.map (highBluePart j))=_
  rw [integral_map (highBluePart_meas j).aemeasurable (by fun_prop : Measurable (fun u:Input=>u.2.val*g u.1)).aestronglyMeasurable]
  rfl

theorem highBlue_mass_nn (P : ChannelLaw) (j : ℕ) : 0≤highWMoment (highBlueMark j P) 0 := by
  unfold highWMoment
  simp only [pow_zero,mul_one]
  exact integral_nonneg fun u=>u.2.property.1

theorem highFull_mass_pos {prior : Law} {Γ : ChannelLaw} (hr : Regular prior) (hCal : Calibrated prior Γ) :
    0<highWMoment (pushPair avoid_cont Γ Γ) 0 := by
  have H := highCalibrated_weighted_projection (hCal.push hCal avoid_cont avoid_affine)
    (measurable_const (a:= (1:ℝ)))
  simp only [mul_one] at H
  have hp : 0<(∫ u:UnitInterval,u.val ∂(pushScalar avoid_cont prior prior).toMeasure) := by
    have hi := compact_int (P:=(pushScalar avoid_cont prior prior).toMeasure) continuous_subtypeVal
    have hnn := integral_nonneg (μ:=(pushScalar avoid_cont prior prior).toMeasure) (f:=fun u:UnitInterval=>u.val) fun u:UnitInterval=>u.property.1
    by_contra nh
    have hzero := le_antisymm (le_of_not_gt nh) hnn
    have hz := (integral_eq_zero_iff_of_nonneg (f:=fun u:UnitInterval=>u.val) (fun u:UnitInterval=>u.property.1) hi).1 hzero
    have no := (positive_avoid hr).and hz
    exact (Filter.nonempty_of_mem no).elim fun u hu=>hu.1.ne' hu.2
  simpa only [highWMoment,pow_zero,mul_one,H] using hp

theorem highRetained_mass_pos (P : ChannelLaw) {j : ℕ} (hj : 0<j)
    (hm : 0<highWMoment P 0) : 0<highWMoment (highRetainedMark j P) 0 := by
  let g (u : Input) := u.2.val*(1-(1-u.2.val)^j)
  have hM : highWMoment (highRetainedMark j P) 0=(∫ u:Input,g u ∂P.toMeasure) := by
    unfold highWMoment
    simp only [pow_zero,mul_one]
    change (∫ u:Input,u.2.val ∂P.toMeasure.map (highNoBlue ∘ highBlueLift j))=_
    rw [integral_map (highNoBlue_meas.comp (highBlueLift_meas j)).aemeasurable
      (show Measurable (fun u:Input=>u.2.val) from measurable_subtypeVal.comp measurable_snd).aestronglyMeasurable]
    rfl
  have hG (u : Input) : 0≤g u := mul_nonneg u.2.property.1 (sub_nonneg.2
    (pow_le_one₀ (sub_nonneg.2 u.2.property.2) (sub_le_self _ u.2.property.1)))
  have hI : Integrable g P.toMeasure := compact_int (by unfold g; fun_prop)
  rw [hM]
  by_contra no
  have he := le_antisymm (le_of_not_gt no) (integral_nonneg hG)
  have hZ := (integral_eq_zero_iff_of_nonneg hG hI).1 he
  have hA : ∀ᵐ u:Input ∂P.toMeasure,u.2.val=0 := by
    filter_upwards [hZ] with u hu
    by_contra ne
    have ha : 0<u.2.val := lt_of_le_of_ne u.2.property.1 (Ne.symm ne)
    have hb : (1-u.2.val)^j<1 := pow_lt_one₀ (sub_nonneg.2 u.2.property.2) (by linarith) hj.ne'
    exact (mul_pos ha (sub_pos.2 hb)).ne' hu
  have H : (∫ u:Input,u.2.val ∂P.toMeasure)=0 :=
    (integral_congr_ae hA).trans (by simp)
  have hm' : 0<(∫ u:Input,u.2.val ∂P.toMeasure) := by simpa [highWMoment] using hm
  exact hm'.ne' H

end Response.SATSign

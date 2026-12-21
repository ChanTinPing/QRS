module

public import SATReverseVisibleMean
@[expose] public section

/-! No approximation here: selection by the actual recorded incoming
zero and a visible function gives exactly the scalar residual density
on the opposite clause record. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity

variable {d : ℕ} {Γ : SignedReports d}

theorem kept_measure (p : WholeHalf) (c : ClauseRecord) (h : ValidMarkedHalf p) :
    (∫⁻ r,miss (rootWarning r) (edgeReadWeight ((p,r),c)) ∂halfFullKernel p) =
      ENNReal.ofReal (retain (bareRound.U p) (clauseFieldVal c)) := by
  have ht := bareRound.U_range p
  have hq := sub_pos.mpr ((mul_le_of_le_one_right ht.1 (clauseFieldVal_range c).2).trans_lt ht.2)
  let y := (ENNReal.ofReal (1-bareRound.U p*clauseFieldVal c))⁻¹
  have he : (fun r=>miss (rootWarning r) (edgeReadWeight ((p,r),c))) =
      (fun r=>miss (rootWarning r) y) := by
    funext r
    cases hr : rootWarning r
    · have hl : (joinActualEdge ((p,r),c)).2 ∈ allFalseMarksᶜ :=
        fun hb=>Bool.false_ne_true (hr.symm.trans hb.1)
      rw [edgeReadWeight,edgeReciprocal,indicator_of_mem hl]
      change miss false ((ENNReal.ofReal (1-(p 0).val*(c.1.1 0).val*(c.1.2 0).val))⁻¹) = _
      rw [mul_assoc,← (bareRound_actual p h.1).2.2]
      rfl
    · rfl
  rw [he,miss_integral (halfFullKernel p) rootWarning_measurable y,
    retain,ENNReal.ofReal_div_of_pos hq,div_eq_mul_inv,(bareRound_actual p h.1).2.2]
  rw [← (bareRound_actual p h.1).2.2]
  apply congrArg (· * y)
  rw [(bareRound_actual p h.1).2.2]
  exact rawHalf_given_bit p h.2 false

theorem kept_mass (c : ClauseRecord) :
    (∫⁻ v,miss (vSignal v) (edgeReadWeight (v,c)) ∂variableCavityRecordLaw) =
      ENNReal.ofReal (keepMean (clauseFieldVal c)) := by
  have hm : Measurable (fun v=>miss (vSignal v) (edgeReadWeight (v,c))) :=
    miss_meas vSignal_meas (edgeReadWeight_measurable.comp measurable_prodMk_right)
  have h := clauseFieldVal_range c
  have h₀ : Measurable (fun v=>ENNReal.ofReal (retain (variableFieldLive v) (clauseFieldVal c))) :=
    ((measurable_const.sub vMeasure).div
      (measurable_const.sub (vMeasure.mul measurable_const))).ennreal_ofReal
  rw [keepMean,ofReal_integral_eq_lintegral_ofReal (keep_integrable h)
    (.of_forall fun v=>(sub_nonneg.mpr (vInterior v).2.le).trans (retain_range (vInterior v) h).1),
    variableCavityRecordLaw,Measure.lintegral_compProd hm,Measure.lintegral_compProd h₀]
  apply lintegral_congr_ae
  filter_upwards [bareValid_ae,halfFullKernel_root_mass] with p hp hr
  simp only [vRaw p _ hp,lintegral_const,measure_univ,mul_one]
  exact kept_measure p c ⟨hp,hr⟩

theorem kept_tilt (n : ℕ) (u : Bool) (c : ClauseRecord) :
    (∫⁻ v,edgeReadWeight (v,c) * ENNReal.ofReal (keepTilt n (edgePoint n u (v,c)))
      ∂variableCavityRecordLaw) = ENNReal.ofReal (residual n c) := by
  let y := clauseShapeEstimator n (literalClauseLabel n c)
  have hp : 0 < keepMean y := baseMiss_pos.trans_le (keepMean_range (clauseShapeEstimator_range n _)).1
  have he : (fun v=>edgeReadWeight (v,c) * ENNReal.ofReal (keepTilt n (edgePoint n u (v,c)))) =
      (fun v=>miss (vSignal v) (edgeReadWeight (v,c)) * ENNReal.ofReal ((keepMean y)⁻¹)) := by
    funext v
    rw [keepTilt,visibleY_point]
    change edgeReadWeight (v,c) * ENNReal.ofReal (if vSignal v then 0 else (keepMean y)⁻¹) = _
    cases h : vSignal v <;> simp [miss]
  rw [he,lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,kept_mass,
    ENNReal.ofReal_inv_of_pos hp,residual,ENNReal.ofReal_div_of_pos hp,div_eq_mul_inv]

#print axioms kept_mass
#print axioms kept_tilt
end Response.SATModel.ReverseReport.Cavity

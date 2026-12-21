module

public import SATReverseOneSidedComplete
@[expose] public section

/-! XXVI (9): a bounded tilt after integrating out the entrance half.
The unclipped experiment uses no conditioning by the total socket
mass of bit 0; this is a subprobability first, followed by a local
weight. All bounds apply to the common cavity law for every depth. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity

variable {d : ℕ} {Γ : SignedReports d}

def retain (x y : ℝ) := (1-x)/(1-x*y)

theorem retain_range {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Icc 0 1) :
    retain x y ∈ Icc (1-x) 1 := by
  have h := sub_pos.mpr ((mul_le_of_le_one_right hx.1 hy.2).trans_lt hx.2)
  unfold retain
  exact ⟨(le_div_iff₀ h).mpr (mul_le_of_le_one_right (sub_nonneg.mpr hx.2.le)
    (sub_le_self _ (mul_nonneg hx.1 hy.1))),
    (div_le_iff₀ h).mpr (by rw [one_mul];exact sub_le_sub_left (mul_le_of_le_one_right hx.1 hy.2) _)⟩

theorem retain_lip {x y z : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    |retain x y-retain x z| ≤ (1-x)⁻¹ * |y-z| := by
  have hp := sub_pos.mpr hx.2
  have hq : 1-x ≤ 1-x*y := sub_le_sub_left (mul_le_of_le_one_right hx.1 hy.2) _
  have hr : 1-x ≤ 1-x*z := sub_le_sub_left (mul_le_of_le_one_right hx.1 hz.2) _
  have h₁ := hp.trans_le hq
  have h₂ := hp.trans_le hr
  have he : retain x y - retain x z = ((1-x)*x)/((1-x*y)*(1-x*z))*(y-z) := by
    unfold retain
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg hp.le hx.1) (mul_nonneg h₁.le h₂.le))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [inv_eq_one_div,div_le_div_iff₀ (mul_pos h₁ h₂) hp,one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hx.2.le) hp.le).trans
    (mul_le_mul hq hr hp.le h₁.le)

def keepMean (y : ℝ) :=
  ∫ v,retain (variableFieldLive v) y ∂variableCavityRecordLaw

def baseMiss := ∫ v,1-variableFieldLive v ∂variableCavityRecordLaw

def keepLip := ∫ v,variableFieldInv v ∂variableCavityRecordLaw

theorem keepMean_meas : Measurable keepMean := by
  have hm : Measurable (fun p : ℝ × VariableRecord=>retain (variableFieldLive p.2) p.1) := by
    have hx := vMeasure
    unfold retain
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem vInterior (v : VariableRecord) : variableFieldLive v ∈ Ico 0 1 :=
  (interiorized variableFieldVal v).property

theorem base_integrable :
    Integrable (fun v=>1-variableFieldLive v) variableCavityRecordLaw :=
  NorthRoundState.integrable_unit_variable _ (measurable_const.sub vMeasure)
    (fun v=>⟨sub_nonneg.mpr (vInterior v).2.le,sub_le_self _ (vInterior v).1⟩)

theorem baseMiss_pos : 0 < baseMiss := by
  have hn (v : VariableRecord) : 0 ≤ 1-variableFieldLive v := sub_nonneg.mpr (vInterior v).2.le
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro h
  have hz : ENNReal.ofReal baseMiss = 0 := by rw [←h,ENNReal.ofReal_zero]
  rw [baseMiss,ofReal_integral_eq_lintegral_ofReal base_integrable (.of_forall hn)] at hz
  have hm : Measurable (fun v=>ENNReal.ofReal (1-variableFieldLive v)) :=
    (measurable_const.sub vMeasure).ennreal_ofReal
  obtain ⟨v,hv⟩ := ((lintegral_eq_zero_iff hm).mp hz).exists
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (vInterior v).2)).ne' hv

theorem keep_integrable {y : ℝ} (hy : y ∈ Icc 0 1) :
    Integrable (fun v=>retain (variableFieldLive v) y) variableCavityRecordLaw :=
  NorthRoundState.integrable_unit_variable _
    ((measurable_const.sub vMeasure).div (measurable_const.sub (vMeasure.mul measurable_const)))
    (fun v=>⟨(sub_nonneg.mpr (vInterior v).2.le).trans (retain_range (vInterior v) hy).1,
      (retain_range (vInterior v) hy).2⟩)

theorem keepMean_range {y : ℝ} (hy : y ∈ Icc 0 1) : keepMean y ∈ Icc baseMiss 1 :=
  ⟨integral_mono base_integrable (keep_integrable hy) (fun v=>(retain_range (vInterior v) hy).1),
    (integral_mono (keep_integrable hy) (integrable_const 1)
      (fun v=>(retain_range (vInterior v) hy).2)).trans_eq (by simp)⟩

theorem keepMean_lip {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    |keepMean y-keepMean z| ≤ keepLip * |y-z| := by
  have hi : Integrable variableFieldInv variableCavityRecordLaw := by
    simpa only [pow_one,variableFieldInv,Function.comp_def] using variableInterior_moment 1
  rw [keepMean,keepMean,←integral_sub (keep_integrable hy) (keep_integrable hz),
    keepLip,←integral_mul_const]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono ((keep_integrable hy).sub (keep_integrable hz)).abs
    (hi.mul_const _) fun v=>retain_lip (vInterior v) hy hz

theorem normalized_ratio {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    |keepMean y/keepMean z-1| ≤ (keepLip/baseMiss)*|y-z| := by
  have hp := baseMiss_pos.trans_le (keepMean_range hz).1
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (keepMean_lip hy hz) hp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (keepMean_lip hy hz))
      baseMiss_pos (keepMean_range hz).1)

#print axioms baseMiss_pos
#print axioms normalized_ratio
end Response.SATModel.ReverseReport.Cavity

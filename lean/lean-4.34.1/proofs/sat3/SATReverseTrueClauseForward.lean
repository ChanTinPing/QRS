module

public import SATReverseLiteralFixedEdgeStep
public import SATReverseCommonForwardLimit
@[expose] public section

/-! Actual XXV(7) on the clause orientation. A clause's field is
the product of its two original variable fields, while its public
read only reveals their two bare truncations and the actual
conjunction bit. Its inverse moments are paid by one original arm. -/
noncomputable section
open scoped Classical ENNReal Topology
open Set MeasureTheory Filter ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def clauseFieldVal (p : ClauseRecord) : ℝ := (p.1.1 0).val*(p.1.2 0).val

theorem clauseFieldVal_measurable : Measurable clauseFieldVal := by unfold clauseFieldVal; fun_prop

theorem mul_unitInterval {a b : ℝ} (ha : a∈Icc 0 1) (hb : b∈Icc 0 1) : a*b∈Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem clauseFieldVal_range (p : ClauseRecord) : clauseFieldVal p∈Icc 0 1 :=
  mul_unitInterval (p.1.1 0).property (p.1.2 0).property

def clausePhysicalInverse (p : ClauseRecord) : ℝ := (1-clauseFieldVal p)⁻¹

theorem clausePhysicalInverse_measurable : Measurable clausePhysicalInverse :=
  (measurable_const.sub clauseFieldVal_measurable).inv

theorem clausePhysicalInverse_nonneg (p : ClauseRecord) : 0≤clausePhysicalInverse p :=
  inv_nonneg.mpr (sub_nonneg.mpr (clauseFieldVal_range p).2)

theorem clauseBareLeft_law :
    Measure.map (fun p : ClauseRecord => p.1.1) clauseCavityRecordLaw=wholeBareLaw := by
  change Measure.map (Prod.fst ∘ Prod.fst) clauseCavityRecordLaw=_
  rw [← Measure.map_map measurable_fst measurable_fst]
  change Measure.map Prod.fst clauseCavityRecordLaw.fst=_
  unfold clauseCavityRecordLaw
  rw [Measure.fst_compProd,Measure.map_fst_prod,measure_univ,one_smul]

theorem clauseBareRight_law :
    Measure.map (fun p : ClauseRecord => p.1.2) clauseCavityRecordLaw=wholeBareLaw := by
  change Measure.map (Prod.snd ∘ Prod.fst) clauseCavityRecordLaw=_
  rw [← Measure.map_map measurable_snd measurable_fst]
  change Measure.map Prod.snd clauseCavityRecordLaw.fst=_
  unfold clauseCavityRecordLaw
  rw [Measure.fst_compProd,Measure.map_snd_prod,measure_univ,one_smul]

theorem clausePhysicalInverse_pow (m : ℕ) :
    Integrable (fun p => (clausePhysicalInverse p)^m) clauseCavityRecordLaw := by
  let q := fun p : ClauseRecord => p.1.1 0
  have hqM : Measurable q := (measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)
  have hq : Measure.map q clauseCavityRecordLaw=Boundary.prior.toMeasure := by
    change Measure.map ((fun p : WholeHalf => p 0) ∘ (fun p : ClauseRecord => p.1.1))
      clauseCavityRecordLaw=_
    have hp : Measurable (fun p : ClauseRecord => p.1.1) :=
      measurable_fst.comp measurable_fst
    rw [← Measure.map_map (measurable_pi_apply 0) hp,clauseBareLeft_law]
    exact wholeBareLaw_readField 0
  have hInv : Integrable (invGapPower m ∘ q) clauseCavityRecordLaw :=
    (integrable_map_measure (invGapPower_measurable m).aestronglyMeasurable hqM.aemeasurable).1
      (hq.symm ▸ boundary_inverse_gap_pow m)
  have hFin : ∀ᵐ p ∂clauseCavityRecordLaw,(q p).val<1 := by
    have hB := Boundary.regular.1
    rw [← hq] at hB
    exact (ae_map_iff hqM.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp hB
  refine hInv.mono' (clausePhysicalInverse_measurable.pow_const m).aestronglyMeasurable ?_
  filter_upwards [hFin] with p hP
  rw [Real.norm_of_nonneg (pow_nonneg (clausePhysicalInverse_nonneg p) _)]
  have hY : clauseFieldVal p≤(q p).val := mul_le_of_le_one_right (p.1.1 0).property.1 (p.1.2 0).property.2
  exact pow_le_pow_left₀ (clausePhysicalInverse_nonneg p)
    (inv_anti₀ (sub_pos.mpr hP) (sub_le_sub_left hY _)) _

def clauseShapeEstimator (n : ℕ) (r : (BareShape n×BareShape n)×Bool) : ℝ :=
  (finiteShapeField n r.1.1).val*(finiteShapeField n r.1.2).val

theorem clauseShapeEstimator_range (n : ℕ) (r : (BareShape n×BareShape n)×Bool) :
    clauseShapeEstimator n r∈Icc 0 1 :=
  mul_unitInterval (finiteShapeField n r.1.1).property (finiteShapeField n r.1.2).property

theorem mul_unitInterval_gap {a b u v : ℝ}
    (_ha : a∈Icc 0 1) (hb : b∈Icc 0 1) (hu : u∈Icc 0 1) :
    |a*b-u*v|≤|a-u|+|b-v| := by
  have h := abs_add_le (b*(a-u)) (u*(b-v))
  rw [show b*(a-u)+u*(b-v)=a*b-u*v by ring,abs_mul,abs_mul,
    abs_of_nonneg hb.1,abs_of_nonneg hu.1] at h
  exact h.trans (add_le_add (mul_le_of_le_one_left (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hu.2))

theorem clauseShapeEstimator_tendsto :
    Tendsto (fun n => ∫ p, |clauseFieldVal p-clauseShapeEstimator n (literalClauseLabel n p)|
      ∂clauseCavityRecordLaw) atTop (𝓝 0) := by
  have hz := true_whole_shapeField_tendsto.const_mul (2:ℝ)
  simp only [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_)
  let e := fun p : WholeHalf => |(wholeShapeField n p).val-(p 0).val|
  have he : Measurable e := continuous_abs.measurable.comp
    ((measurable_subtypeVal.comp (wholeShapeField_measurable n)).sub
      (measurable_subtypeVal.comp (measurable_pi_apply 0)))
  have heI : Integrable e wholeBareLaw := (integrable_const (1:ℝ)).mono' he.aestronglyMeasurable
    (.of_forall fun x => by
      unfold e
      rw [Real.norm_eq_abs,abs_abs]
      exact abs_le.mpr ⟨by linarith only [(x 0).property.2,(wholeShapeField n x).property.1],
        by linarith only [(x 0).property.1,(wholeShapeField n x).property.2]⟩)
  have h1 : Integrable (fun p : ClauseRecord=>e p.1.1) clauseCavityRecordLaw :=
    (integrable_map_measure he.aestronglyMeasurable
      (measurable_fst.comp measurable_fst).aemeasurable).1 (clauseBareLeft_law.symm ▸ heI)
  have h2 : Integrable (fun p : ClauseRecord=>e p.1.2) clauseCavityRecordLaw :=
    (integrable_map_measure he.aestronglyMeasurable
      (measurable_snd.comp measurable_fst).aemeasurable).1 (clauseBareRight_law.symm ▸ heI)
  have hP :
      (∫ p,|clauseFieldVal p-clauseShapeEstimator n (literalClauseLabel n p)| ∂clauseCavityRecordLaw)
        ≤ ∫ p,e p.1.1+e p.1.2 ∂clauseCavityRecordLaw := by
    apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (h1.add h2)
    refine .of_forall (fun p => ?_)
    have h := mul_unitInterval_gap (p.1.1 0).property (p.1.2 0).property (wholeShapeField n p.1.1).property
      (v:=(wholeShapeField n p.1.2).val)
    rw [abs_sub_comm (p.1.1 0).val,abs_sub_comm (p.1.2 0).val] at h
    exact h
  have hL : (∫ p : ClauseRecord,e p.1.1 ∂clauseCavityRecordLaw)=∫ p,e p ∂wholeBareLaw := by
    rw [← clauseBareLeft_law]
    exact (integral_map (measurable_fst.comp measurable_fst).aemeasurable he.aestronglyMeasurable).symm
  have hR : (∫ p : ClauseRecord,e p.1.2 ∂clauseCavityRecordLaw)=∫ p,e p ∂wholeBareLaw := by
    rw [← clauseBareRight_law]
    exact (integral_map (measurable_snd.comp measurable_fst).aemeasurable he.aestronglyMeasurable).symm
  rw [integral_add h1 h2,hL,hR,← two_mul] at hP
  exact hP

theorem trueClauseCavityPriceVanishes :
    Tendsto (fun n => ∫ p,
      fixedPriceWeight clauseCavityRecordLaw clausePhysicalInverse (literalClauseLabel n) p*
        (fixedScalarGap clauseFieldVal p)^2 ∂fixedReportPair clauseCavityRecordLaw (literalClauseLabel n))
      atTop (𝓝 0) :=
  fixedPriceVanishes clauseCavityRecordLaw clauseFieldVal_measurable clauseFieldVal_range
    clausePhysicalInverse_measurable (by simpa only [pow_one] using clausePhysicalInverse_pow 1)
    (clausePhysicalInverse_pow 18) clausePhysicalInverse_nonneg literalClauseLabel
    literalClauseLabel_measurable clauseShapeEstimator clauseShapeEstimator_range clauseShapeEstimator_tendsto

#print axioms clausePhysicalInverse_pow
#print axioms trueClauseCavityPriceVanishes
end Response.SATModel.ReverseReport


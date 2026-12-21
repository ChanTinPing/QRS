module

public import SATReverseNormalizedActualTransition
public import SATReverseLiteralFixedEdgeStep
@[expose] public section

/-! Exact XXV(4) in the reverse (clause) orientation. The endpoint
is a normalized conditional measure on the complete original right
record; the two physical cavity laws have not been swapped by
renaming just their fields. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem map_snd_paid_product {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    {r : A×B→ℝ≥0∞} (hr : Measurable r) :
    Measure.map Prod.snd ((μ.prod ν).withDensity r)=ν.withDensity (fun b=>∫⁻ a,r (a,b) ∂μ) := by
  ext q hq
  rw [Measure.map_apply measurable_snd hq,withDensity_apply _ (hq.preimage measurable_snd),
    withDensity_apply _ hq]
  have he : Prod.snd ⁻¹' q = (univ : Set A) ×ˢ q := by ext p; simp
  rw [he,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod_symm' _ hr]

theorem conditional_paid_product_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    {r : A×B→ℝ≥0∞} (hr : Measurable r) {s : Set A} {t : Set B}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    let V := (ν.restrict t).withDensity (fun b=>∫⁻ a in s,r (a,b) ∂μ)
    Measure.map Prod.snd (cond ((μ.prod ν).withDensity r) (s ×ˢ t))=normLaw V := by
  let R := ((μ.restrict s).prod (ν.restrict t)).withDensity r
  let V := (ν.restrict t).withDensity (fun b=>∫⁻ a in s,r (a,b) ∂μ)
  have hR : (((μ.prod ν).withDensity r).restrict (s ×ˢ t))=R := by
    rw [restrict_withDensity (hs.prod ht),← Measure.prod_restrict]
  have hV : Measure.map Prod.snd R=V := map_snd_paid_product _ _ hr
  have hMV : ((μ.prod ν).withDensity r) (s ×ˢ t)=V univ := by
    rw [← Measure.restrict_apply_univ,hR,← hV,Measure.map_apply measurable_snd MeasurableSet.univ,
      preimage_univ]
  change Measure.map Prod.snd (cond ((μ.prod ν).withDensity r) (s ×ˢ t))=(V univ)⁻¹ • V
  rw [ProbabilityTheory.cond,hMV,hR,Measure.map_smul _ measurable_snd.aemeasurable,hV]

theorem conditional_paid_product_normalized_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : A×B → ℝ≥0∞} (hr : Measurable r) {s : Set A} {t : Set B}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : μ s≠0) (hT : ν t≠0) :
    Measure.map Prod.snd (ProbabilityTheory.cond ((μ.prod ν).withDensity r) (s ×ˢ t)) =
    normLaw ((ProbabilityTheory.cond ν t).withDensity
      (fun b=>∫⁻ a,r (a,b) ∂ProbabilityTheory.cond μ s)) := by
  let g := fun b => ∫⁻ a in s,r (a,b) ∂μ
  have hg : Measurable g := hr.lintegral_prod_left'
  have he : (fun b => ∫⁻ a,r (a,b) ∂ProbabilityTheory.cond μ s) = (μ s)⁻¹ • g := by
    funext b
    rw [ProbabilityTheory.cond,lintegral_smul_measure]
    rfl
  have hCond : ProbabilityTheory.cond ν t = (ν t)⁻¹ • ν.restrict t := rfl
  rw [he,hCond,withDensity_smul_measure,withDensity_smul _ hg,smul_smul,normLaw_smul]
  · exact conditional_paid_product_right μ ν hr hs ht
  · exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top ν t))
      (ENNReal.inv_ne_zero.mpr (measure_ne_top μ s))
  · exact (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hT)) (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hS))).ne

theorem literal_transition_eq_reciprocal_right {s : Set VariableRecord} {t : Set ClauseRecord}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : variableCavityRecordLaw s≠0) (hT : clauseCavityRecordLaw t≠0)
    (hKeep : ∀ p∈s ×ˢ t,(joinActualEdge p).2∈allFalseMarksᶜ) :
    Measure.map Prod.snd (ProbabilityTheory.cond
      (Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw) (s ×ˢ t)) =
      normLaw ((ProbabilityTheory.cond clauseCavityRecordLaw t).withDensity
        (fun b=> ∫⁻ a,reciprocalOnly (a,b) ∂ProbabilityTheory.cond variableCavityRecordLaw s)) := by
  rw [split_rootedActualEdge]
  let M := variableCavityRecordLaw.prod clauseCavityRecordLaw
  have hEq : (M.withDensity edgeReadWeight).restrict (s×ˢt) =
      (M.withDensity reciprocalOnly).restrict (s×ˢt) := by
    rw [restrict_withDensity (hs.prod ht),restrict_withDensity (hs.prod ht)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (hs.prod ht) (μ:=M)] with p hp
    change allFalseMarksᶜ.indicator (fun _ : MarkedTriple => (edgeNormalizer (joinActualEdge p).1)⁻¹)
      (joinActualEdge p).2 = reciprocalOnly p
    rw [indicator_of_mem (hKeep p hp)]
    rfl
  have heM := congrArg (fun μ : Measure (VariableRecord×ClauseRecord)=>μ Set.univ) hEq
  rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ] at heM
  have hC : ProbabilityTheory.cond (M.withDensity edgeReadWeight) (s×ˢt) =
      ProbabilityTheory.cond (M.withDensity reciprocalOnly) (s×ˢt) := by
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,heM,hEq]
  change Measure.map Prod.snd (ProbabilityTheory.cond (M.withDensity edgeReadWeight) (s×ˢt))=_
  rw [hC]
  exact conditional_paid_product_normalized_right variableCavityRecordLaw clauseCavityRecordLaw
    reciprocalOnly_measurable hs ht hS hT

theorem fixedEdgeLabel_transition_right (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool) (h : ¬ (a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0) :
    Measure.map Prod.snd (ProbabilityTheory.cond
      (Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw)
      (variableLabelCell n a ×ˢ clauseLabelCell n b)) =
    normLaw ((ProbabilityTheory.cond clauseCavityRecordLaw (clauseLabelCell n b)).withDensity
      (fun z => ∫⁻ y,reciprocalOnly (y,z) ∂ProbabilityTheory.cond variableCavityRecordLaw (variableLabelCell n a))) := by
  refine literal_transition_eq_reciprocal_right
    ((measurableSet_singleton _).preimage (literalVariableLabel_measurable n))
    ((measurableSet_singleton _).preimage (literalClauseLabel_measurable n)) ha hb ?_
  intro p hp hFail
  apply h
  have h1 : literalVariableLabel n p.1=a := hp.1
  have h2 : literalClauseLabel n p.2=b := hp.2
  exact ⟨(congrArg Prod.snd h1).symm.trans hFail.1,
    (congrArg Prod.snd h2).symm.trans (Bool.and_eq_true_iff.mpr ⟨hFail.2.1,hFail.2.2⟩)⟩

#print axioms conditional_paid_product_normalized_right
#print axioms fixedEdgeLabel_transition_right
end Response.SATModel.ReverseReport


module

public import SATReverseActualLocalCharge
public import SATReverseRectangleMass
public import SATReverseForwardCellLimit
public import SATReverseEntropyTailPay
@[expose] public section

/-! A single original socket under actual fixed-depth labels: its
unmodified-to-cavity KL vanishes on both sides. The full forward
record is used inside each KL, and zero cells pay zero. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open MeasureTheory Set Filter InformationTheory ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def physicalEdgeJoint : Measure (VariableRecord×ClauseRecord) :=
  Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw

theorem legalLabel_rectangle_weight (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool) (h : ¬(a.2=true ∧ b.2=true)) :
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b) =
      ((variableCavityRecordLaw.prod clauseCavityRecordLaw).withDensity reciprocalOnly)
        (variableLabelCell n a ×ˢ clauseLabelCell n b) := by
  let E := variableLabelCell n a ×ˢ clauseLabelCell n b
  have hE : MeasurableSet E :=
    ((measurableSet_singleton a).preimage (literalVariableLabel_measurable n)).prod
      ((measurableSet_singleton b).preimage (literalClauseLabel_measurable n))
  rw [physicalEdgeJoint,split_rootedActualEdge,withDensity_apply _ hE,withDensity_apply _ hE]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hE] with w hw
  have h1 : literalVariableLabel n w.1=a := hw.1
  have h2 : literalClauseLabel n w.2=b := hw.2
  have hOK : (joinActualEdge w).2∈allFalseMarksᶜ := by
    intro hFail
    apply h
    exact ⟨(congrArg Prod.snd h1).symm.trans hFail.1,
      (congrArg Prod.snd h2).symm.trans (Bool.and_eq_true_iff.mpr ⟨hFail.2.1,hFail.2.2⟩)⟩
  change allFalseMarksᶜ.indicator (fun _ : MarkedTriple => (edgeNormalizer (joinActualEdge w).1)⁻¹)
    (joinActualEdge w).2=reciprocalOnly w
  rw [indicator_of_mem hOK]
  rfl

theorem physicalLabel_rectangle_mass_left (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool) (h : ¬(a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0) :
    let ξ := variableFixedCavity n a
    let ν := clauseFixedCavity n b
    let f := meanCompatCavity ν clauseFieldVal ∘ interiorized variableFieldVal
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b) =
      variableCavityRecordLaw (variableLabelCell n a)*clauseCavityRecordLaw (clauseLabelCell n b) *
        ENNReal.ofReal (∫ z,f z ∂ξ) := by
  rw [legalLabel_rectangle_weight n a b h]
  have he : reciprocalOnly=(fun p : VariableRecord×ClauseRecord=>
    (ENNReal.ofReal (1-variableFieldVal p.1*clauseFieldVal p.2))⁻¹) := by
    funext p
    unfold reciprocalOnly edgeNormalizer joinActualEdge variableFieldVal clauseFieldVal
    rw [mul_assoc]
  rw [he]
  exact reciprocal_product_rectangle_actual_mass variableCavityRecordLaw clauseCavityRecordLaw
    ((measurableSet_singleton a).preimage (literalVariableLabel_measurable n))
    ((measurableSet_singleton b).preimage (literalClauseLabel_measurable n))
    ha hb variableFieldVal_measurable clauseFieldVal_measurable variableFieldVal_interior
    (.of_forall clauseFieldVal_range) (by
      simpa only [pow_one,Function.comp_def,reportCavity,variableLabelCell,clauseLabelCell] using
        (reportCavity_integrable (r:=literalVariableLabel n) variableCavityRecordLaw
          (variableInterior_moment 1) a))

theorem physicalLabel_rectangle_mass_right (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool) (h : ¬(a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0) :
    let ξ := clauseFixedCavity n b
    let ν := variableFixedCavity n a
    let f := meanCompatCavity ν variableFieldVal ∘ interiorized clauseFieldVal
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b) =
      variableCavityRecordLaw (variableLabelCell n a)*clauseCavityRecordLaw (clauseLabelCell n b) *
        ENNReal.ofReal (∫ z,f z ∂ξ) := by
  rw [legalLabel_rectangle_weight n a b h]
  have hS : MeasurableSet (variableLabelCell n a) :=
    (measurableSet_singleton a).preimage (literalVariableLabel_measurable n)
  have hT : MeasurableSet (clauseLabelCell n b) :=
    (measurableSet_singleton b).preimage (literalClauseLabel_measurable n)
  have h := reciprocal_product_rectangle_actual_mass clauseCavityRecordLaw variableCavityRecordLaw
    hT hS hb ha clauseFieldVal_measurable variableFieldVal_measurable clauseFieldVal_interior
    (.of_forall variableFieldVal_range) (by
      simpa only [pow_one,Function.comp_def,reportCavity,variableLabelCell,clauseLabelCell] using
        (reportCavity_integrable (r:=literalClauseLabel n) clauseCavityRecordLaw (clauseInterior_moment 1) b))
  dsimp only at h
  rw [mul_comm (clauseCavityRecordLaw _) (variableCavityRecordLaw _)] at h
  dsimp only [variableFixedCavity,clauseFixedCavity,reportCavity,variableLabelCell,clauseLabelCell]
  convert h using 1 <;> try rfl
  change ((variableCavityRecordLaw.prod clauseCavityRecordLaw).withDensity reciprocalOnly)
    (variableLabelCell n a ×ˢ clauseLabelCell n b) =
    ((clauseCavityRecordLaw.prod variableCavityRecordLaw).withDensity
      (fun p=>(ENNReal.ofReal (1-clauseFieldVal p.1*variableFieldVal p.2))⁻¹))
      (clauseLabelCell n b ×ˢ variableLabelCell n a)
  rw [withDensity_apply _ (hS.prod hT),withDensity_apply _ (hT.prod hS),
    ← Measure.prod_restrict,← Measure.prod_restrict,
    ← Measure.prod_swap,lintegral_map reciprocalOnly_measurable measurable_swap]
  apply lintegral_congr
  intro p
  unfold reciprocalOnly edgeNormalizer joinActualEdge variableFieldVal clauseFieldVal
  simp only [Prod.swap]
  rw [show (p.2.1 0).val*(p.1.1.1 0).val*(p.1.1.2 0).val =
    (p.1.1.1 0).val*(p.1.1.2 0).val*(p.2.1 0).val by ring]

theorem physicalLabel_rectangle_dead (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool)
    (h : (a.2=true ∧ b.2=true) ∨ variableCavityRecordLaw (variableLabelCell n a)=0 ∨
      clauseCavityRecordLaw (clauseLabelCell n b)=0) :
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b)=0 := by
  let E := variableLabelCell n a ×ˢ clauseLabelCell n b
  have hE : MeasurableSet E :=
    ((measurableSet_singleton a).preimage (literalVariableLabel_measurable n)).prod
      ((measurableSet_singleton b).preimage (literalClauseLabel_measurable n))
  rw [physicalEdgeJoint,split_rootedActualEdge,withDensity_apply _ hE]
  rcases h with hbad | ha | hb
  · have h0 : ∀ᵐ p ∂(variableCavityRecordLaw.prod clauseCavityRecordLaw).restrict E,edgeReadWeight p=0 := by
      filter_upwards [ae_restrict_mem hE] with p hp
      have h1 : literalVariableLabel n p.1=a := hp.1
      have h2 : literalClauseLabel n p.2=b := hp.2
      have hFail : (joinActualEdge p).2∈allFalseMarks :=
        ⟨(congrArg Prod.snd h1).trans hbad.1,
          (Bool.and_eq_true_iff.mp ((congrArg Prod.snd h2).trans hbad.2)).1,
          (Bool.and_eq_true_iff.mp ((congrArg Prod.snd h2).trans hbad.2)).2⟩
      change allFalseMarksᶜ.indicator (fun _ : MarkedTriple => (edgeNormalizer (joinActualEdge p).1)⁻¹)
        (joinActualEdge p).2=0
      exact indicator_of_notMem (show (joinActualEdge p).2∉allFalseMarksᶜ from not_not_intro hFail) _
    rw [lintegral_congr_ae h0,lintegral_zero]
  · have hZ : (variableCavityRecordLaw.prod clauseCavityRecordLaw) E=0 := by
      rw [show E=variableLabelCell n a ×ˢ clauseLabelCell n b from rfl,Measure.prod_prod,ha,zero_mul]
    rw [Measure.restrict_eq_zero.mpr hZ,lintegral_zero_measure]
  · have hZ : (variableCavityRecordLaw.prod clauseCavityRecordLaw) E=0 := by
      rw [show E=variableLabelCell n a ×ˢ clauseLabelCell n b from rfl,Measure.prod_prod,hb,mul_zero]
    rw [Measure.restrict_eq_zero.mpr hZ,lintegral_zero_measure]

#print axioms physicalLabel_rectangle_mass_left
#print axioms physicalLabel_rectangle_mass_right
#print axioms physicalLabel_rectangle_dead
end Response.SATModel.ReverseReport


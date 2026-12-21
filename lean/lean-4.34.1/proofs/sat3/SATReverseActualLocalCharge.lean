module

public import SATReverseReciprocalRealConnector
public import SATReverseFixedCavityDisintegration
public import SATReverseForwardChargeCountable
@[expose] public section

/-! The local paid KL of the actual signed socket on either
orientation, against the unchanged native cavity on the same
positive public record. All selected forward marks remain in the
experiment. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter InformationTheory ProbabilityTheory Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def variableFieldVal (p : VariableRecord) : ℝ := (p.1 0).val

theorem variableFieldVal_measurable : Measurable variableFieldVal :=
  halfField_measurable.comp measurable_fst

theorem variableFieldVal_range (p : VariableRecord) : variableFieldVal p∈Icc 0 1 :=
  (p.1 0).property

theorem variableFieldVal_interior : ∀ᵐ p ∂variableCavityRecordLaw,variableFieldVal p∈Ico 0 1 := by
  have hM : Measurable (fun p : WholeHalf=>p 0) := measurable_pi_apply 0
  have hL : Measure.map (fun p : WholeHalf=>p 0) wholeBareLaw=Boundary.prior.toMeasure :=
    wholeBareLaw_readField 0
  have h := Boundary.regular.1
  rw [← hL] at h
  have hA := (ae_map_iff hM.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp h
  have hF : Measure.map Prod.fst variableCavityRecordLaw=wholeBareLaw :=
    Measure.fst_compProd wholeBareLaw halfFullKernel
  have hp : MeasurePreserving Prod.fst variableCavityRecordLaw wholeBareLaw := ⟨measurable_fst,hF⟩
  exact (hp.quasiMeasurePreserving.ae hA).mono fun p h=>⟨(variableFieldVal_range p).1,h⟩

theorem clauseFieldVal_interior : ∀ᵐ p ∂clauseCavityRecordLaw,clauseFieldVal p∈Ico 0 1 := by
  have hM : Measurable (fun p : WholeHalf=>p 0) := measurable_pi_apply 0
  have hL : Measure.map (fun p : WholeHalf=>p 0) wholeBareLaw=Boundary.prior.toMeasure :=
    wholeBareLaw_readField 0
  have h := Boundary.regular.1
  rw [← hL] at h
  have hA := (ae_map_iff hM.aemeasurable (measurableSet_lt measurable_subtypeVal measurable_const)).mp h
  have hp : MeasurePreserving (fun p : ClauseRecord=>p.1.1) clauseCavityRecordLaw wholeBareLaw :=
    ⟨measurable_fst.comp measurable_fst,clauseBareLeft_law⟩
  exact (hp.quasiMeasurePreserving.ae hA).mono fun p h=>⟨(clauseFieldVal_range p).1,
    (mul_le_of_le_one_right (p.1.1 0).property.1 (p.1.2 0).property.2).trans_lt h⟩

theorem variableInterior_moment (m : ℕ) :
    Integrable (fun p=>(fieldInverse (interiorized variableFieldVal p))^m) variableCavityRecordLaw := by
  let F := fun p : VariableRecord=>p.1 0
  have hF : Measurable F := (measurable_pi_apply 0).comp measurable_fst
  have hM : Measure.map F variableCavityRecordLaw=Boundary.prior.toMeasure := by
    change Measure.map ((fun p : WholeHalf=>p 0) ∘ Prod.fst) variableCavityRecordLaw=_
    rw [← Measure.map_map (measurable_pi_apply 0) measurable_fst]
    change Measure.map _ variableCavityRecordLaw.fst=_
    rw [show variableCavityRecordLaw.fst=wholeBareLaw from Measure.fst_compProd wholeBareLaw halfFullKernel]
    exact wholeBareLaw_readField 0
  have hI : Integrable (invGapPower m ∘ F) variableCavityRecordLaw :=
    (integrable_map_measure (invGapPower_measurable m).aestronglyMeasurable hF.aemeasurable).1
      (hM.symm ▸ boundary_inverse_gap_pow m)
  apply hI.congr
  filter_upwards [variableFieldVal_interior] with p hp
  simp only [Function.comp_apply,fieldInverse,interiorized_eq hp,variableFieldVal,invGapPower,F]

theorem clauseInterior_moment (m : ℕ) :
    Integrable (fun p=>(fieldInverse (interiorized clauseFieldVal p))^m) clauseCavityRecordLaw := by
  apply (clausePhysicalInverse_pow m).congr
  filter_upwards [clauseFieldVal_interior] with p hp
  simp only [fieldInverse,interiorized_eq hp,clausePhysicalInverse]

def actualFixedEdgeJoint (n : ℕ) (a : BareShape n×Bool) (b : (BareShape n×BareShape n)×Bool) :
    Measure (VariableRecord×ClauseRecord) :=
  ProbabilityTheory.cond
    (Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw)
    (variableLabelCell n a ×ˢ clauseLabelCell n b)

def variableFixedCavity (n : ℕ) (a : BareShape n×Bool) : Measure VariableRecord :=
  reportCavity variableCavityRecordLaw (literalVariableLabel n) a

def clauseFixedCavity (n : ℕ) (b : (BareShape n×BareShape n)×Bool) : Measure ClauseRecord :=
  reportCavity clauseCavityRecordLaw (literalClauseLabel n) b

theorem actual_variable_fixed_charge (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool) (h : ¬(a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0) :
    let ξ := variableFixedCavity n a
    let ν := clauseFixedCavity n b
    let X := interiorized variableFieldVal
    let f := meanCompatCavity ν clauseFieldVal ∘ X
    let F := ∫ z,f z ∂ξ
    ENNReal.ofReal F * klDiv ((actualFixedEdgeJoint n a b).map Prod.fst) ξ ≤
      ENNReal.ofReal (4*(∫ z,fieldInverse (X z) ∂ξ)*
        (∫ p,cavityPairCharge (fieldInverse ∘ X) (fun z=>(X z).val) p ∂ξ.prod ξ)) := by
  let ξ := variableFixedCavity n a
  let ν := clauseFixedCavity n b
  let X := interiorized variableFieldVal
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure ha
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure hb
  have hX := (ProbabilityTheory.cond_absolutelyContinuous (μ:=variableCavityRecordLaw)
    (s:=variableLabelCell n a)).ae_le variableFieldVal_interior
  have hY : ∀ᵐ w ∂ν,clauseFieldVal w∈Icc 0 1 := .of_forall clauseFieldVal_range
  have h8 : Integrable (fun a=>(fieldInverse (X a))^8) ξ :=
    reportCavity_integrable variableCavityRecordLaw (variableInterior_moment 8) a
  have hI : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,variableFixedCavity] using
      (reportCavity_integrable (r:=literalVariableLabel n) variableCavityRecordLaw (variableInterior_moment 1) a)
  have hp := fixedEdgeLabel_transition n a b h ha hb
  have he : (fun z=>∫⁻ w,reciprocalOnly (z,w) ∂ν)=reciprocalFibre ν variableFieldVal clauseFieldVal := by
    funext z
    apply lintegral_congr
    intro w
    unfold reciprocalOnly edgeNormalizer joinActualEdge variableFieldVal clauseFieldVal
    rw [mul_assoc]
  change (actualFixedEdgeJoint n a b).map Prod.fst=
    normLaw (ξ.withDensity (fun z=>∫⁻ w,reciprocalOnly (z,w) ∂ν)) at hp
  rw [he,reciprocalFibre_normalized_eq_paid ξ ν variableFieldVal_measurable
    clauseFieldVal_measurable hX hY hI] at hp
  dsimp only
  rw [hp]
  exact paidCavity_without_reverse ξ ν (interiorized_measurable variableFieldVal_measurable)
    clauseFieldVal_measurable hY hI h8

theorem actual_clause_fixed_charge (n : ℕ) (a : BareShape n×Bool)
    (b : (BareShape n×BareShape n)×Bool) (h : ¬(a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0) :
    let ξ := clauseFixedCavity n b
    let ν := variableFixedCavity n a
    let X := interiorized clauseFieldVal
    let f := meanCompatCavity ν variableFieldVal ∘ X
    let F := ∫ z,f z ∂ξ
    ENNReal.ofReal F * klDiv ((actualFixedEdgeJoint n a b).map Prod.snd) ξ ≤
      ENNReal.ofReal (4*(∫ z,fieldInverse (X z) ∂ξ)*
        (∫ p,cavityPairCharge (fieldInverse ∘ X) (fun z=>(X z).val) p ∂ξ.prod ξ)) := by
  let ξ := clauseFixedCavity n b
  let ν := variableFixedCavity n a
  let X := interiorized clauseFieldVal
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure hb
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure ha
  have hX := (ProbabilityTheory.cond_absolutelyContinuous (μ:=clauseCavityRecordLaw)
    (s:=clauseLabelCell n b)).ae_le clauseFieldVal_interior
  have hY : ∀ᵐ w ∂ν,variableFieldVal w∈Icc 0 1 := .of_forall variableFieldVal_range
  have h8 : Integrable (fun a=>(fieldInverse (X a))^8) ξ :=
    reportCavity_integrable clauseCavityRecordLaw (clauseInterior_moment 8) b
  have hI : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,clauseFixedCavity] using
      (reportCavity_integrable (r:=literalClauseLabel n) clauseCavityRecordLaw (clauseInterior_moment 1) b)
  have hp := fixedEdgeLabel_transition_right n a b h ha hb
  have he : (fun z=>∫⁻ w,reciprocalOnly (w,z) ∂ν)=reciprocalFibre ν clauseFieldVal variableFieldVal := by
    funext z
    apply lintegral_congr
    intro w
    unfold reciprocalOnly edgeNormalizer joinActualEdge variableFieldVal clauseFieldVal
    rw [mul_assoc,mul_comm (w.1 0).val]
  change (actualFixedEdgeJoint n a b).map Prod.snd=
    normLaw (ξ.withDensity (fun z=>∫⁻ w,reciprocalOnly (w,z) ∂ν)) at hp
  rw [he,reciprocalFibre_normalized_eq_paid ξ ν clauseFieldVal_measurable
    variableFieldVal_measurable hX hY hI] at hp
  dsimp only
  rw [hp]
  exact paidCavity_without_reverse ξ ν (interiorized_measurable clauseFieldVal_measurable)
    variableFieldVal_measurable hY hI h8

#print axioms actual_variable_fixed_charge
#print axioms actual_clause_fixed_charge
end Response.SATModel.ReverseReport


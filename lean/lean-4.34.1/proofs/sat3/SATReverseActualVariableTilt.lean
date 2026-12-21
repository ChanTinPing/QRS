module

public import SATReverseActualBitDisintegration
public import SATReverseActualVariableLimit
@[expose] public section

/-! Identify the bare-cell likelihood from the genuine variable
record, including the selected bit and its exact mass in the
pre-reciprocal cavity. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def finiteBareCell (n : ℕ) (s : BareShape n) : Measure (FieldWindow n) :=
  reportCavity (bareWindowLaw n).toMeasure (readBareShape n) s

theorem literal_variable_likelihood (n : ℕ) (a : VariableLabel n)
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0) :
    variableCavityRecordLaw (variableLabelCell n a)=
      actualShapeMass n a.1*ENNReal.ofReal (reverseBitMean (finiteBareCell n a.1) (cutRead n) a.2) ∧
    meanCompatCavity (variableFixedCavity n a) variableFieldVal=
      reverseBitLikelihood (finiteBareCell n a.1) (cutRead n) a.2 := by
  let f := fun p : WholeHalf=>p n
  have hf : MeasurePreserving f wholeBareLaw (bareWindowLaw n).toMeasure :=
    ⟨measurable_pi_apply n,wholeBareLaw_window n⟩
  let S := reportFibre (readBareShape n) a.1
  have hS : MeasurableSet S := reportFibre_measurable (readBareShape_measurable n) a.1
  have he : variableLabelCell n a=(f ⁻¹' S) ×ˢ (variableBitEvent a.2) := by
    ext p
    change (actualShapeReport n p.1,rootWarning p.2)=a ↔
      (actualShapeReport n p.1=a.1 ∧ rootWarning p.2=a.2)
    exact Prod.ext_iff
  have hK : ∀ᵐ p ∂wholeBareLaw,halfFullKernel p (variableBitEvent a.2)=
      ENNReal.ofReal (bitMass (cutRead n (f p)) a.2) := by
    filter_upwards [halfFullKernel_root_mass,wholeBareLaw_sameRootField] with p hp hr
    unfold cutRead f
    rw [hr n,rawHalf_given_bit p hp a.2]
  have hM : Measurable (cutRead n) := measurable_subtypeVal.comp (windowField_meas n)
  have hL : (wholeBareLaw ⊗ₘ halfFullKernel) ((f ⁻¹' S) ×ˢ (variableBitEvent a.2))≠0 := by
    rw [← he]
    exact ha
  obtain ⟨hMass,hMap⟩ := bareMarked_selected hf (variableBitEvent_measurable a.2)
    hM (fun u=>(windowField n u).property) a.2 hK hS hL
  rw [← he] at hMass hMap
  have hP : ∀ᵐ p ∂variableCavityRecordLaw,cutRead n (f p.1)=variableFieldVal p := by
    have hfst : MeasurePreserving Prod.fst variableCavityRecordLaw wholeBareLaw :=
      ⟨measurable_fst,Measure.fst_compProd wholeBareLaw halfFullKernel⟩
    filter_upwards [hfst.quasiMeasurePreserving.ae wholeBareLaw_sameRootField] with p hp
    exact congrArg Subtype.val (hp n)
  have hAe := (ProbabilityTheory.cond_absolutelyContinuous (μ:=variableCavityRecordLaw)
    (s:=variableLabelCell n a)).ae_le hP
  exact ⟨hMass,selected_cavity_likelihood (hf.measurable.comp measurable_fst) hM
    (g:=variableFieldVal) hAe a.2 hMap⟩

def visibleTransition {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    (ξ : Measure A) (x : A→InteriorField) (τ : Measure U) (y : U→ℝ) (b : Bool) : Measure A :=
  let g := reverseBitLikelihood τ y b ∘ x
  paidPositiveTilt ξ g (∫ z,g z ∂ξ)

theorem physical_clause_record_bill (n : ℕ) (a : VariableLabel n) (b : ClauseLabel n)
    (h : ¬(a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0)
    (τ : Measure (FieldWindow n)) :
    let ξ := clauseFixedCavity n b
    let X := interiorized clauseFieldVal
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b) *
      klDiv ((actualFixedEdgeJoint n a b).map Prod.snd) (visibleTransition ξ X τ (cutRead n) a.2) =
    clauseCavityRecordLaw (clauseLabelCell n b) * actualShapeMass n a.1 *
      reverseRefreshBill ξ X (finiteBareCell n a.1) τ (cutRead n) a.2 := by
  let ξ := clauseFixedCavity n b
  let ν := variableFixedCavity n a
  let X := interiorized clauseFieldVal
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure hb
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure ha
  have hX := (ProbabilityTheory.cond_absolutelyContinuous (μ:=clauseCavityRecordLaw)
    (s:=clauseLabelCell n b)).ae_le clauseFieldVal_interior
  have hY : ∀ᵐ w ∂ν,variableFieldVal w∈Icc 0 1 := .of_forall variableFieldVal_range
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
  have hm := physicalLabel_rectangle_mass_right n a b h ha hb
  obtain ⟨hM,hL⟩ := literal_variable_likelihood n a ha
  dsimp only [ν] at hp hm
  rw [hL] at hp
  rw [hM,hL] at hm
  dsimp only [visibleTransition,reverseRefreshBill]
  rw [hp,hm]
  unfold ξ
  ac_rfl

#print axioms literal_variable_likelihood
#print axioms physical_clause_record_bill
end Response.SATModel.ReverseReport

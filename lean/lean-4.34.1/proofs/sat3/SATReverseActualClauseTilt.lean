module

public import SATReverseActualVariableTilt
public import SATReverseActualClauseLimit
@[expose] public section

/-! A clause exposes only the conjunction of the child warnings.
The two independent bare windows turn into a single joint tilt.
We order the product as second times first to match the unchanged
sibling convention. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def pairCutRead (n : ℕ) (p : FieldWindow n×FieldWindow n) := cutRead n p.2*cutRead n p.1

theorem pairCutRead_mem (n : ℕ) (p : FieldWindow n×FieldWindow n) :
    pairCutRead n p∈Icc 0 1 :=
  mul_unitInterval (windowField n p.2).property (windowField n p.1).property

theorem pairWindow_warning (n : ℕ) (b : Bool) :
    ∀ᵐ p ∂wholeBareLaw.prod wholeBareLaw,
    (halfFullKernel ∥ₖ halfFullKernel) p (clauseBitEvent b)=
      ENNReal.ofReal (bitMass (pairCutRead n (p.1 n,p.2 n)) b) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass,
    Measure.quasiMeasurePreserving_snd.ae halfFullKernel_root_mass,
    Measure.quasiMeasurePreserving_fst.ae wholeBareLaw_sameRootField,
    Measure.quasiMeasurePreserving_snd.ae wholeBareLaw_sameRootField] with p hp hq hL hR
  have ht : ((halfFullKernel p.1).prod (halfFullKernel p.2)) (clauseBitEvent true)=
      ENNReal.ofReal (pairCutRead n (p.1 n,p.2 n)) := by
    have he : clauseBitEvent true=variableBitEvent true ×ˢ variableBitEvent true := by
      ext z
      exact Bool.and_eq_true_iff
    rw [he,Measure.prod_prod,rawHalf_given_bit p.1 hp true,rawHalf_given_bit p.2 hq true]
    change ENNReal.ofReal (p.1 0).val*ENNReal.ofReal (p.2 0).val=
      ENNReal.ofReal ((windowField n (p.2 n)).val*(windowField n (p.1 n)).val)
    rw [← ENNReal.ofReal_mul (p.1 0).property.1,hL n,hR n,mul_comm]
  rw [Kernel.parallelComp_apply]
  cases b
  · have he : clauseBitEvent false=(clauseBitEvent true)ᶜ := by
      ext z
      simp [clauseBitEvent]
    rw [he,measure_compl (clauseBitEvent_measurable _) (measure_ne_top _ _),measure_univ,ht]
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (pairCutRead_mem n (p.1 n,p.2 n)).1]
    rfl
  · exact ht

theorem literal_clause_likelihood (n : ℕ) (b : ClauseLabel n)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0) :
    let ρ := (finiteBareCell n b.1.1).prod (finiteBareCell n b.1.2)
    clauseCavityRecordLaw (clauseLabelCell n b)=actualShapeMass n b.1.1*actualShapeMass n b.1.2*
      ENNReal.ofReal (reverseBitMean ρ (pairCutRead n) b.2) ∧
    meanCompatCavity (clauseFixedCavity n b) clauseFieldVal=
      reverseBitLikelihood ρ (pairCutRead n) b.2 := by
  let g := fun p : WholeHalf=>p n
  let f := Prod.map g g
  have hf₀ : MeasurePreserving g wholeBareLaw (bareWindowLaw n).toMeasure :=
    ⟨measurable_pi_apply n,wholeBareLaw_window n⟩
  have hf := hf₀.prod hf₀
  let S := reportFibre (readBareShape n) b.1.1
  let T := reportFibre (readBareShape n) b.1.2
  have hs : MeasurableSet S := reportFibre_measurable (readBareShape_measurable n) _
  have ht : MeasurableSet T := reportFibre_measurable (readBareShape_measurable n) _
  have he : clauseLabelCell n b=(f ⁻¹' (S ×ˢ T)) ×ˢ (clauseBitEvent b.2) := by
    ext p
    change ((actualShapeReport n p.1.1,actualShapeReport n p.1.2),
      rootWarning p.2.1 && rootWarning p.2.2)=b ↔
      ((actualShapeReport n p.1.1=b.1.1 ∧ actualShapeReport n p.1.2=b.1.2) ∧
      (rootWarning p.2.1 && rootWarning p.2.2)=b.2)
    rw [Prod.ext_iff]
    exact and_congr Prod.ext_iff Iff.rfl
  have hM : Measurable (cutRead n) := measurable_subtypeVal.comp (windowField_meas n)
  have hY : Measurable (pairCutRead n) := (hM.comp measurable_snd).mul (hM.comp measurable_fst)
  have hL : (wholeBareLaw.prod wholeBareLaw ⊗ₘ (halfFullKernel ∥ₖ halfFullKernel))
      ((f ⁻¹' (S ×ˢ T)) ×ˢ (clauseBitEvent b.2))≠0 := by
    rw [← he]
    exact hb
  obtain ⟨hMass,hMap⟩ := bareMarked_selected hf (clauseBitEvent_measurable b.2)
    hY (pairCutRead_mem n) b.2 (pairWindow_warning n b.2) (hs.prod ht) hL
  dsimp only [f] at he
  rw [← he,Measure.prod_prod,← cond_product_rect _ _ hs ht] at hMass
  rw [← he,← cond_product_rect _ _ hs ht] at hMap
  have hP : ∀ᵐ p ∂clauseCavityRecordLaw,pairCutRead n (f p.1)=clauseFieldVal p := by
    have hfst : MeasurePreserving Prod.fst clauseCavityRecordLaw (wholeBareLaw.prod wholeBareLaw) :=
      ⟨measurable_fst,Measure.fst_compProd _ (halfFullKernel ∥ₖ halfFullKernel)⟩
    have hA : ∀ᵐ p ∂wholeBareLaw.prod wholeBareLaw,
        windowField n (p.1 n)=p.1 0 ∧ windowField n (p.2 n)=p.2 0 :=
      ((Measure.quasiMeasurePreserving_fst.ae wholeBareLaw_sameRootField).mono fun _ h=>h n).and
        ((Measure.quasiMeasurePreserving_snd.ae wholeBareLaw_sameRootField).mono fun _ h=>h n)
    filter_upwards [hfst.quasiMeasurePreserving.ae hA] with p hp
    change (windowField n (p.1.2 n)).val*(windowField n (p.1.1 n)).val=
      (p.1.1 0).val*(p.1.2 0).val
    rw [hp.1,hp.2,mul_comm]
  have hAe := (ProbabilityTheory.cond_absolutelyContinuous (μ:=clauseCavityRecordLaw)
    (s:=clauseLabelCell n b)).ae_le hP
  exact ⟨hMass,selected_cavity_likelihood (hf.measurable.comp measurable_fst) hY
    (g:=clauseFieldVal) hAe b.2 hMap⟩

theorem physical_variable_record_bill (n : ℕ) (a : VariableLabel n) (b : ClauseLabel n)
    (h : ¬(a.2=true ∧ b.2=true))
    (ha : variableCavityRecordLaw (variableLabelCell n a)≠0)
    (hb : clauseCavityRecordLaw (clauseLabelCell n b)≠0)
    (τ : Measure (FieldWindow n × FieldWindow n)) :
    let ξ := variableFixedCavity n a
    let X := interiorized variableFieldVal
    physicalEdgeJoint (variableLabelCell n a ×ˢ clauseLabelCell n b) *
      klDiv ((actualFixedEdgeJoint n a b).map Prod.fst) (visibleTransition ξ X τ (pairCutRead n) b.2) =
    variableCavityRecordLaw (variableLabelCell n a) * (actualShapeMass n b.1.1 * actualShapeMass n b.1.2) *
      reverseRefreshBill ξ X ((finiteBareCell n b.1.1).prod (finiteBareCell n b.1.2)) τ (pairCutRead n) b.2 := by
  let ξ := variableFixedCavity n a
  let ν := clauseFixedCavity n b
  let X := interiorized variableFieldVal
  let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure ha
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure hb
  have hX := (ProbabilityTheory.cond_absolutelyContinuous (μ:=variableCavityRecordLaw)
    (s:=variableLabelCell n a)).ae_le variableFieldVal_interior
  have hY : ∀ᵐ w ∂ν,clauseFieldVal w∈Icc 0 1 := .of_forall clauseFieldVal_range
  have hI : Integrable (fieldInverse ∘ X) ξ := by
    simpa only [pow_one,Function.comp_def,X,ξ,variableFixedCavity] using
      (reportCavity_integrable (r:=literalVariableLabel n) variableCavityRecordLaw (variableInterior_moment 1) a)
  have hp := fixedEdgeLabel_transition n a b h ha hb
  have he : (fun z=>∫⁻ w,reciprocalOnly (z,w) ∂ν)=reciprocalFibre ν variableFieldVal clauseFieldVal := by
    funext z
    apply lintegral_congr
    intro w
    unfold reciprocalOnly edgeNormalizer joinActualEdge clauseFieldVal variableFieldVal
    rw [mul_assoc]
  change (actualFixedEdgeJoint n a b).map Prod.fst=
    normLaw (ξ.withDensity (fun z=>∫⁻ w,reciprocalOnly (z,w) ∂ν)) at hp
  rw [he,reciprocalFibre_normalized_eq_paid ξ ν variableFieldVal_measurable
    clauseFieldVal_measurable hX hY hI] at hp
  have hm := physicalLabel_rectangle_mass_left n a b h ha hb
  obtain ⟨hM,hL⟩ := literal_clause_likelihood n b hb
  dsimp only [ν] at hp hm
  rw [hL] at hp
  rw [hM,hL] at hm
  dsimp only [visibleTransition,reverseRefreshBill]
  rw [hp,hm]
  unfold ξ
  ac_rfl

#print axioms physical_variable_record_bill
#print axioms pairWindow_warning
#print axioms literal_clause_likelihood
end Response.SATModel.ReverseReport

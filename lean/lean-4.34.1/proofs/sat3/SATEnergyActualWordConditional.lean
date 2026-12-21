module

public import SATEnergyNestedActualWordReads
public import SATEnergyWordCylinder
@[expose] public section

/-! A cylinder's next-word reading under the actual finite-depth word
sampler is exactly the conditional expectation in the unchanged
physical marked-root world. The not-read zero cells play no role. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Function
namespace Response.SATModel.EnergyBridge

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

theorem finiteReadMean_along_map (μ : Measure Ω) (w : Ω→AtWordPort X) (hw : Measurable w)
    (g : AtWordPort X→ℝ) (a : X) :
    finiteReadMean μ (atPortLabel ∘ w) (g ∘ w) a =
      finiteReadMean (Measure.map w μ) atPortLabel g a := by
  let S := atPortLabel ⁻¹' ({a} : Set X)
  have hS : MeasurableSet S := (measurable_of_countable (atPortLabel : AtWordPort X→X)) (measurableSet_singleton _)
  change (∫ x in w ⁻¹' S,g (w x) ∂μ)/μ.real (w ⁻¹' S) =
    (∫ p in S,g p ∂Measure.map w μ)/(Measure.map w μ).real S
  rw [Measure.real,Measure.real,Measure.map_apply hw hS]
  congr 1
  exact (setIntegral_map hS (measurable_of_countable g).aestronglyMeasurable hw.aemeasurable).symm

omit [Countable X] [MeasurableSingletonClass X] in
theorem markContinuation_integral_read (ν : Measure (CountedReport X)) (g : AtWordPort X→ℝ)
    (a : X) (h : (wordSocketLaw ν) {a}≠0) :
    (∫ p,g p ∂markContinuation ν a) = finiteReadMean (atWordPortLaw ν) atPortLabel g a := by
  rw [markContinuation,ite_eq_right h,ProbabilityTheory.cond,integral_smul_measure]
  simp only [finiteReadMean,Measure.real,ENNReal.toReal_inv,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem markedCells_positive_ae (μ : Measure Ω) {a : Ω→X} (ha : Measurable a) :
    ∀ᵐ p ∂μ,(Measure.map a μ) {a p}≠0 := by
  have h (x : X) : ∀ᵐ p ∂μ,a p=x → (Measure.map a μ) {x}≠0 := by
    by_cases h0 : Measure.map a μ {x}=0
    · rw [Measure.map_apply ha (measurableSet_singleton _)] at h0
      have hS : a ⁻¹' ({x} : Set X)={p : Ω | a p=x} := by
        ext p
        simp
      rw [hS] at h0
      have hNo : ∀ᵐ p ∂μ,a p≠x := ae_iff.mpr (by simpa only [ne_eq,not_not] using h0)
      exact hNo.mono (fun _ h1 h2=>False.elim (h1 h2))
    · exact Eventually.of_forall (fun _ _=>h0)
  filter_upwards [ae_all_iff.2 h] with p hp
  exact hp (a p) rfl

theorem wordRead_actual_condExp (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure (CountedReport X)) (w : Ω→AtWordPort X) (hw : Measurable w)
    (hW : Measure.map w μ=atWordPortLaw ν) (g : AtWordPort X→ℝ)
    (hg : ∀ p,‖g p‖≤1) :
    (fun x=>∫ p,g p ∂markContinuation ν (atPortLabel (w x))) =ᵐ[μ]
      μ[g ∘ w | (inferInstance : MeasurableSpace X).comap (atPortLabel ∘ w)] := by
  let a := atPortLabel ∘ w
  have ha : Measurable a := (measurable_of_countable atPortLabel).comp hw
  have hA : Measure.map a μ=wordSocketLaw ν := by
    unfold a
    rw [← Measure.map_map (measurable_of_countable _) hw,hW,atWordPort_map]
  have hI : Integrable (g ∘ w) μ := (integrable_const (1:ℝ)).mono'
    ((measurable_of_countable g).comp hw).aestronglyMeasurable (Eventually.of_forall fun x=>hg (w x))
  have hP := markedCells_positive_ae μ ha
  rw [hA] at hP
  filter_upwards [countableReadMean_ae_condExp μ ha (g ∘ w) hI (fun x=>hg (w x)),hP]
    with x hx hpos
  change (∫ p,g p ∂markContinuation ν (a x))=_
  rw [markContinuation_integral_read ν g _ hpos,← hW,← finiteReadMean_along_map μ w hw]
  exact hx

theorem variableWordRead_actual_condExp (d : ℕ) (g : AtWordPort (SignedLiteralEdgeReport d)→ℝ)
    (hg : ∀ p,‖g p‖≤1) :
    (fun x=>∫ p,g p ∂markContinuation (actualVariableSignedWordLaw d)
      (atPortLabel (actualVariableNamedRead d x))) =ᵐ[actualVariableNamedWorldLaw]
      actualVariableNamedWorldLaw[g ∘ actualVariableNamedRead d |
        (inferInstance : MeasurableSpace (SignedLiteralEdgeReport d)).comap (atPortLabel ∘ actualVariableNamedRead d)] :=
  wordRead_actual_condExp _ _ _ (actualVariableNamedRead_measurable d) (actualVariableNamedRead_word d) g hg

theorem clauseWordRead_actual_condExp (d : ℕ) (g : AtWordPort (SignedLiteralEdgeReport d)→ℝ)
    (hg : ∀ p,‖g p‖≤1) :
    (fun x=>∫ p,g p ∂markContinuation (actualClauseSignedWordLaw d)
      (atPortLabel (actualClauseNamedRead d x))) =ᵐ[actualClauseNamedWorldLaw]
      actualClauseNamedWorldLaw[g ∘ actualClauseNamedRead d |
        (inferInstance : MeasurableSpace (SignedLiteralEdgeReport d)).comap (atPortLabel ∘ actualClauseNamedRead d)] :=
  wordRead_actual_condExp _ _ _ (actualClauseNamedRead_measurable d) (actualClauseNamedRead_word d) g hg

#print axioms wordRead_actual_condExp
#print axioms variableWordRead_actual_condExp
#print axioms clauseWordRead_actual_condExp
end Response.SATModel.EnergyBridge

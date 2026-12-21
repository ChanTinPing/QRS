module

public import SATReverseVariableInsertLift
@[expose] public section

noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory InformationTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
abbrev SignalPort (d : ℕ) := AtWordPort (SignedLiteralEdgeReport d)

def routedWordLaw (d : ℕ) (v : List RouteDigit) (s : Bool) (a : SignedLiteralEdgeReport d) :
    Measure (SignalPort d) :=
  let C := cutByCode d a.2 v
  if s then clauseForwardContinuation d a.1 a.2 C.v.law
    else variableForwardContinuation d a.1 a.2 (C.l.law.prod C.r.law)

instance routedWordLaw_prob (s : Bool) : IsProbabilityMeasure (routedWordLaw d v s a) := by
  cases s
  · exact variableForwardContinuation_probability _ _ _ _
  · exact clauseForwardContinuation_probability _ _ _ _

theorem clause_integral_same (h : Agrees d true v a b)
    (f g : SignalPort d→ℝ≥0∞)
    (hf : ∀ x y, WordAgrees d true v x y → f x=g y) :
    ∫⁻ w,f w ∂routedWordLaw d v true a = ∫⁻ w,g w ∂routedWordLaw d v true b := by
  obtain ⟨hh,hv⟩ := h.clause
  have hb : a.2.2.1=b.2.2.1 := congrArg Prod.fst h.2.1
  simp only [routedWordLaw,ite_true,clauseForwardContinuation,maskedClauseContinuation,
    hh,hv,hb,h.1]
  split
  · rw [lintegral_dirac,lintegral_dirac]
    exact hf _ _ (.same _ _ _)
  · rw [lintegral_map (measurable_of_countable f) (clauseContinuationRead_measurable _ _),
      lintegral_map (measurable_of_countable g) (clauseContinuationRead_measurable _ _)]
    exact lintegral_congr (fun z=>hf _ _ (clause_lift h z))

theorem variable_panel_integral_same (h : Agrees d false v a b)
    (f g : SignalPort d→ℝ≥0∞)
    (hf : ∀ x y, WordAgrees d false v x y → f x=g y) (P : StarPanel d) :
    ∫⁻ w,f w ∂variablePanelMeasure d a.1 (panelOfEdge d a.2) P =
      ∫⁻ w,g w ∂variablePanelMeasure d b.1 (panelOfEdge d b.2) P := by
  simp only [variablePanelMeasure,lintegral_smul_measure,lintegral_sum_measure,
    lintegral_dirac]
  exact congrArg _ (tsum_congr fun j=>hf _ _ (variable_lift h P j))

theorem variable_integral_same (h : Agrees d false v a b)
    (f g : SignalPort d→ℝ≥0∞)
    (hf : ∀ x y, WordAgrees d false v x y → f x=g y) :
    ∫⁻ w,f w ∂routedWordLaw d v false a = ∫⁻ w,g w ∂routedWordLaw d v false b := by
  obtain ⟨hh,hv⟩ := h.variable
  have hb : a.2.2.2=b.2.2.2 := congrArg Prod.snd h.2.1
  simp only [routedWordLaw,Bool.false_eq_true,ite_false,variableForwardContinuation,
    maskedVariableContinuation,hh,hv,hb]
  split
  · rw [lintegral_dirac,lintegral_dirac]
    exact hf _ _ (.same _ _ _)
  · rw [Measure.lintegral_bind (variablePanelKernel d a.1 (panelOfEdge d a.2)).aemeasurable
        (measurable_of_countable f).aemeasurable,
      Measure.lintegral_bind (variablePanelKernel d b.1 (panelOfEdge d b.2)).aemeasurable
        (measurable_of_countable g).aemeasurable]
    exact lintegral_congr (fun z=>variable_panel_integral_same h f g hf (variableReadPanel d z))

theorem routed_integral_same {s : Bool} (h : Agrees d s v a b)
    (f g : SignalPort d→ℝ≥0∞)
    (hf : ∀ x y, WordAgrees d s v x y → f x=g y) :
    ∫⁻ w,f w ∂routedWordLaw d v s a = ∫⁻ w,g w ∂routedWordLaw d v s b := by
  cases s
  · exact variable_integral_same h f g hf
  · exact clause_integral_same h f g hf

#print axioms routed_integral_same
end Response.SATModel.ReverseReport

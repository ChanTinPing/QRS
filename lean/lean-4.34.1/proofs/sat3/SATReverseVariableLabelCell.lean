module

public import SATReverseVariableJointProbe
public import SATReverseClauseWordKL
@[expose] public section

/-! Exact restriction before dividing by the marked-socket mass. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory Set
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def edgeVariableRead : LiteralEdgeWorld→VariableRecord := fun w=>(w.1.1,w.2.1)

theorem edgeVariableRead_measurable : Measurable edgeVariableRead :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

theorem signedNativeJoint (d : ℕ)
    (f : SignedLiteralEdgeReport d → AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) :
    (∫⁻ z,f (atPortLabel z) z ∂atWordPortLaw (actualVariableSignedWordLaw d)) =
      ∑ s : Bool,ENNReal.ofReal Response.SATModel.Boundary.rate *
        ∫⁻ w,∫⁻ p,f (s,literalEdgeReport d w) p ∂variablePanelKernel d s
          (panelOfEdge d (literalEdgeReport d w)) (edgeVariableRead w) ∂rootedClauseWarningLaw := by
  rw [variable_complete_word_positive_negative,Fintype.sum_bool]
  exact congrArg₂ (· + ·) (signedNativePalm d true f) (signedNativePalm d false f)

theorem variable_atPort_restrict (d : ℕ) (s : Bool) (q : LiteralEdgeReport d) :
    (atWordPortLaw (actualVariableSignedWordLaw d)).restrict (atPortLabel ⁻¹' {(s,q)}) =
      ENNReal.ofReal Response.SATModel.Boundary.rate •
        (variablePanelKernel d s (panelOfEdge d q) ∘ₘ
          (rootedClauseWarningLaw.restrict (rootPublicCell d q)).map edgeVariableRead) := by
  let E := (atPortLabel : AtWordPort (SignedLiteralEdgeReport d)→SignedLiteralEdgeReport d) ⁻¹' {(s,q)}
  have hE : MeasurableSet E := (measurable_of_countable _) (measurableSet_singleton _)
  have hQ : MeasurableSet (rootPublicCell d q) :=
    (measurableSet_singleton _).preimage (literalEdgeReport_measurable d)
  ext B hB
  let K := variablePanelKernel d s (panelOfEdge d q)
  let F := fun (a : SignedLiteralEdgeReport d) (p : AtWordPort (SignedLiteralEdgeReport d)) =>
    if a=(s,q) then B.indicator (1 : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) p else 0
  have he : (B ∩ E).indicator (1 : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)=fun z=>F (atPortLabel z) z := by
    funext z
    by_cases hz : atPortLabel z=(s,q) <;> simp [Set.indicator,F,E,hz]
  rw [Measure.restrict_apply hB,← lintegral_indicator_one (hB.inter hE),he,
    signedNativeJoint d F,Finset.sum_eq_single s]
  · rw [_root_.smul_apply,smul_eq_mul,Measure.bind_apply hB K.aemeasurable,
      lintegral_map (K.measurable_coe hB) edgeVariableRead_measurable,
      ← lintegral_indicator hQ]
    congr 1
    apply lintegral_congr
    intro w
    by_cases h : literalEdgeReport d w=q
    · have hw : w∈rootPublicCell d q := h
      rw [indicator_of_mem hw,h]
      simpa only [F,ite_true,K] using
        (lintegral_indicator_one (μ:=K (edgeVariableRead w)) hB)
    · have hw : w∉rootPublicCell d q := h
      rw [indicator_of_notMem hw]
      simp [F,h]
  · intro b _ h
    simp [F,h]
  · simp

#print axioms variable_atPort_restrict
end Response.SATModel.ReverseReport

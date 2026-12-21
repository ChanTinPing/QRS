module

public import SATReverseBitSupport
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

theorem compare_bits {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {b : A → Bool} (hb : Measurable b) {f : A → ℝ≥0∞} (hf : Measurable f)
    {g : ℝ≥0∞} (hg : ∀ x y,b x=false → b y=true → g ≤ f x + f y) :
    (μ (b ⁻¹' {false}) * μ (b ⁻¹' {true}))*g ≤ 2 * ∫⁻ x,f x ∂μ := by
  let S := (b ⁻¹' {false}) ×ˢ (b ⁻¹' {true})
  have hS : MeasurableSet S := ((measurableSet_singleton _).preimage hb).prod
    ((measurableSet_singleton _).preimage hb)
  have ht : (∫⁻ _xy in S,g ∂μ.prod μ) ≤ (∫⁻ xy,f xy.1 + f xy.2 ∂μ.prod μ) := by
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral S _)
    filter_upwards [ae_restrict_mem hS] with xy hxy
    exact hg _ _ hxy.1 hxy.2
  have hh : Measurable (fun p : A×A=>f p.1) := hf.comp measurable_fst
  rw [setLIntegral_const,mul_comm,show (μ.prod μ) S = _ from
    Measure.prod_prod (μ:=μ) (ν:=μ) (b ⁻¹' {false}) (b ⁻¹' {true}),
    lintegral_add_left hh,
    lintegral_prod (fun xy : A×A=>f xy.1) (hf.comp measurable_fst).aemeasurable,
    lintegral_prod_symm (fun xy : A×A=>f xy.2) (hf.comp measurable_snd).aemeasurable] at ht
  simpa only [lintegral_const,measure_univ,mul_one,two_mul] using ht

def edgePoint (d : ℕ) (s : Bool) (p : VariableRecord × ClauseRecord) : SignedLiteralEdgeReport d :=
  (s,literalEdgeReport d (joinActualEdge p))

theorem edgePoint_meas (d : ℕ) (s : Bool) : Measurable (edgePoint d s) :=
  measurable_const.prodMk ((literalEdgeReport_measurable d).comp joinActualEdge_measurable)

theorem weight_live (p : VariableRecord × ClauseRecord)
    (h : vSignal p.1=false ∨ cSignal p.2=false) : 1 ≤ edgeReadWeight p := by
  have hOK : (joinActualEdge p).2∈allFalseMarksᶜ := by
    intro hFail
    rcases h with h|h
    · exact Bool.false_ne_true (h.symm.trans hFail.1)
    · exact Bool.false_ne_true (h.symm.trans (Bool.and_eq_true_iff.mpr ⟨hFail.2.1,hFail.2.2⟩))
  rw [edgeReadWeight,edgeReciprocal,indicator_of_mem hOK,ENNReal.one_le_inv]
  unfold edgeNormalizer
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ (mul_nonneg (mul_nonneg
    (p.1.1 0).property.1 (p.2.1.1 0).property.1) (p.2.1.2 0).property.1))).trans ENNReal.ofReal_one.le

#print axioms compare_bits
#print axioms weight_live
end Response.SATModel.ReverseReport

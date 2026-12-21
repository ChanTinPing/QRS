module

public import SATReverseActualEdgeCavityRead
@[expose] public section

/-! Literal form of XXV(4), on a compatible two-sided observation.
Normalize the two raw cavity fibres first; then read the reciprocal
against the reverse one and pay the true forward normalizer once. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def normLaw {A : Type*} [MeasurableSpace A] (μ : Measure A) : Measure A :=
  (μ Set.univ)⁻¹ • μ

theorem normLaw_smul {A : Type*} [MeasurableSpace A] (μ : Measure A) {c : ℝ≥0∞}
    (h0 : c≠0) (hF : c≠∞) : normLaw (c • μ)=normLaw μ := by
  unfold normLaw
  rw [_root_.smul_apply,smul_eq_mul,ENNReal.mul_inv,smul_smul]
  · rw [show c⁻¹*(μ Set.univ)⁻¹*c = (μ Set.univ)⁻¹*(c⁻¹*c) by ac_rfl,
      ENNReal.inv_mul_cancel h0 hF,mul_one]
  · exact Or.inl h0
  · exact Or.inl hF

theorem conditional_paid_product_normalized {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {r : A×B → ℝ≥0∞} (hr : Measurable r) {s : Set A} {t : Set B}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : μ s≠0) (hT : ν t≠0) :
    Measure.map Prod.fst (ProbabilityTheory.cond ((μ.prod ν).withDensity r) (s ×ˢ t)) =
    normLaw ((ProbabilityTheory.cond μ s).withDensity
      (fun a=>∫⁻ b,r (a,b) ∂ProbabilityTheory.cond ν t)) := by
  let g := fun a => ∫⁻ b in t,r (a,b) ∂ν
  have hg : Measurable g := hr.lintegral_prod_right'
  have he : (fun a => ∫⁻ b,r (a,b) ∂ProbabilityTheory.cond ν t) = (ν t)⁻¹ • g := by
    funext a
    rw [ProbabilityTheory.cond,lintegral_smul_measure]
    rfl
  have hCond : ProbabilityTheory.cond μ s = (μ s)⁻¹ • μ.restrict s := rfl
  rw [he,hCond,withDensity_smul_measure,withDensity_smul _ hg,smul_smul,normLaw_smul]
  · exact conditional_paid_product_left μ ν hr hs ht
  · exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ s))
      (ENNReal.inv_ne_zero.mpr (measure_ne_top ν t))
  · exact (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hS)) (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hT))).ne

def reciprocalOnly (p : VariableRecord×ClauseRecord) : ℝ≥0∞ :=
  (edgeNormalizer (joinActualEdge p).1)⁻¹

theorem reciprocalOnly_measurable : Measurable reciprocalOnly := by
  unfold reciprocalOnly edgeNormalizer joinActualEdge
  fun_prop

theorem literal_transition_eq_reciprocal {s : Set VariableRecord} {t : Set ClauseRecord}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : variableCavityRecordLaw s≠0) (hT : clauseCavityRecordLaw t≠0)
    (hKeep : ∀ p∈s ×ˢ t,(joinActualEdge p).2∈allFalseMarksᶜ) :
    Measure.map Prod.fst (ProbabilityTheory.cond
      (Measure.map (bipartiteSplit : LiteralEdgeWorld→VariableRecord×ClauseRecord) rootedClauseWarningLaw) (s ×ˢ t)) =
      normLaw ((ProbabilityTheory.cond variableCavityRecordLaw s).withDensity
        (fun a=> ∫⁻ b,reciprocalOnly (a,b) ∂ProbabilityTheory.cond clauseCavityRecordLaw t)) := by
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
  change Measure.map Prod.fst (ProbabilityTheory.cond (M.withDensity edgeReadWeight) (s×ˢt))=_
  rw [hC]
  exact conditional_paid_product_normalized variableCavityRecordLaw clauseCavityRecordLaw
    reciprocalOnly_measurable hs ht hS hT

#print axioms conditional_paid_product_normalized
#print axioms literal_transition_eq_reciprocal
end Response.SATModel.ReverseReport


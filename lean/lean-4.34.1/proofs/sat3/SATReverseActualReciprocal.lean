module

public import SATReverseActualCavityWeight
@[expose] public section

/-! Before any label is revealed, the genuine marked edge is the
original independent continuation with the actual reciprocal norm
and the compatibility bit. The normalized one-sided reveal uses
the integral of that same reciprocal against the other read fibre. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def rawLiteralEdge : Measure LiteralEdgeWorld := clauseBareLaw ⊗ₘ rawClauseKernel

def edgeReciprocal (w : LiteralEdgeWorld) : ℝ≥0∞ :=
  allFalseMarksᶜ.indicator (fun _ => (edgeNormalizer w.1)⁻¹) w.2

theorem edgeReciprocal_measurable : Measurable edgeReciprocal := by
  change Measurable ((Prod.snd ⁻¹' allFalseMarksᶜ).indicator
    (fun w : LiteralEdgeWorld => (edgeNormalizer w.1)⁻¹))
  apply Measurable.indicator ?_ (allFalseMarks_measurable.compl.preimage measurable_snd)
  unfold edgeNormalizer
  fun_prop

theorem rootedClauseWarningLaw_reciprocal :
    rootedClauseWarningLaw=rawLiteralEdge.withDensity edgeReciprocal := by
  ext s hs
  rw [withDensity_apply _ hs,← lintegral_indicator hs,rawLiteralEdge,
    Measure.lintegral_compProd (edgeReciprocal_measurable.indicator hs),rootedClauseWarningLaw,
    Measure.compProd_apply hs]
  apply lintegral_congr_ae
  filter_upwards [clauseLegalMeasure_actual] with p hp
  let R := (fun q => (p,q)) ⁻¹' s
  have hm : MeasurableSet R := hs.preimage measurable_prodMk_left
  have he : (fun q => s.indicator edgeReciprocal (p,q)) =
      R.indicator (allFalseMarksᶜ.indicator (fun _ => (edgeNormalizer p)⁻¹)) := by
    rfl
  rw [he,lintegral_indicator hm,lintegral_indicator allFalseMarks_measurable.compl,
    lintegral_const,Measure.restrict_apply_univ,Measure.restrict_apply allFalseMarks_measurable.compl,
    Set.inter_comm _ R]
  exact (hp R hm).trans (by simp [edgeNormalizer,div_eq_mul_inv,mul_comm])

section Side

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem map_fst_paid_product (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    {r : A×B → ℝ≥0∞} (hr : Measurable r) :
    Measure.map Prod.fst ((μ.prod ν).withDensity r) =
      μ.withDensity (fun a=>∫⁻ b,r (a,b) ∂ν) := by
  ext q hq
  rw [Measure.map_apply measurable_fst hq,withDensity_apply _ (hq.preimage measurable_fst),
    withDensity_apply _ hq]
  have he : Prod.fst ⁻¹' q = q ×ˢ (Set.univ : Set B) := by ext p; simp
  rw [he,setLIntegral_prod _ hr.aemeasurable]
  simp only [Measure.restrict_univ]

theorem conditional_paid_product_left (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    {r : A×B → ℝ≥0∞} (hr : Measurable r) {s : Set A} {t : Set B}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    let V := (μ.restrict s).withDensity (fun a=>∫⁻ b in t,r (a,b) ∂ν)
    Measure.map Prod.fst (cond ((μ.prod ν).withDensity r) (s ×ˢ t)) =
      (V Set.univ)⁻¹ • V := by
  let R := ((μ.restrict s).prod (ν.restrict t)).withDensity r
  let V := (μ.restrict s).withDensity (fun a=>∫⁻ b in t,r (a,b) ∂ν)
  have hR : (((μ.prod ν).withDensity r).restrict (s ×ˢ t))=R := by
    rw [restrict_withDensity (hs.prod ht),← Measure.prod_restrict]
  have hV : Measure.map Prod.fst R=V := map_fst_paid_product _ _ hr
  have hMV : ((μ.prod ν).withDensity r) (s ×ˢ t)=V Set.univ := by
    rw [← Measure.restrict_apply_univ, hR,← hV,Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ]
  change Measure.map Prod.fst (cond ((μ.prod ν).withDensity r) (s ×ˢ t))=(V Set.univ)⁻¹ • V
  rw [ProbabilityTheory.cond,hMV,hR,Measure.map_smul _ measurable_fst.aemeasurable,hV]

end Side

#print axioms rootedClauseWarningLaw_reciprocal
#print axioms conditional_paid_product_left
end Response.SATModel.ReverseReport


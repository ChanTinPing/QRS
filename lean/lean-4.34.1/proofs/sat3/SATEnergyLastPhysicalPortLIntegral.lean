module

public import SATEnergyVariableLastMark
@[expose] public section

/-! After the exact physical last occurrence is installed, averaging its
literal signed query gives the genuine rooted-clause single-edge read.
This is before converting the sum over all incoming marks by Campbell. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def appendedLastPortRead (d : ℕ) (w : (WholeStar×WholeClauseHalf)×MarkedPath) :
    SignedLiteralEdgeReport d :=
  variablePortSymbol d true w.1.1.1.1 (appendOpposite w.1.1 w.1.2,w.2)

set_option maxHeartbeats 1600000 in
theorem appendedLastPortRead_measurable (d : ℕ) : Measurable (appendedLastPortRead d) := by
  let X := (WholeStar×WholeClauseHalf)×MarkedPath
  let A : X→RootVariableWorld := fun w=>(appendOpposite w.1.1 w.1.2,w.2)
  have hA : Measurable A :=
    (appendOpposite_measurable.comp (measurable_fst : Measurable (Prod.fst : X→WholeStar×WholeClauseHalf))).prodMk measurable_snd
  let N : X→ℕ := fun w=>w.1.1.1.1
  have hp : Measurable (fun w : X=>w.1.1.1) := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hN : Measurable N := countedDegreeNat_measurable.comp hp
  let G : X×ℕ→SignedLiteralEdgeReport d := fun w=>variablePortSymbol d true w.2 (A w.1)
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro j
    change Measurable (variablePortSymbol d true j ∘ A)
    exact (variablePortSymbol_measurable d true j).comp hA
  change Measurable (G ∘ (fun w=> (w,N w)))
  exact hG.comp (measurable_id.prodMk hN)

theorem actualLastPort_matches_edge (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, ∫⁻ r,f (appendedLastPortRead d (w,r)) ∂halfFullKernel (actualAppendBare w)
      ∂wholeStarLaw.prod wholeChildPrior.toMeasure) =
      ∫⁻ z,f (signedActualEdgeReport d (z,true)) ∂rootedClauseWarningLaw := by
  let g := fun z : LiteralEdgeWorld => f (signedActualEdgeReport d (z,true))
  have hg : Measurable g := (hf.comp (signedActualEdgeReport_measurable d)).comp
    (measurable_id.prodMk measurable_const)
  let G := fun p : BareTriple=>∫⁻ r,g (p,r) ∂clauseLegalMeasure p
  have hG : Measurable G := hg.lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ w,G (appendedOppositeEdgeBare w) ∂wholeStarLaw.prod wholeChildPrior.toMeasure := by
      apply lintegral_congr_ae
      filter_upwards [literalAppendedEdgeTriple_actual] with w hw
      have hM : Measurable (literalAppendedEdgeTriple w.1 w.2) :=
        literalAppendedEdgeTriple_measurable w.1 w.2
      have hProbe : Measurable (fun r : MarkedTriple=>g (appendedOppositeEdgeBare w,r)) :=
        hg.comp measurable_prodMk_left
      change (∫⁻ r,f (variablePortSymbol d true w.1.1.1 (appendOpposite w.1 w.2,r))
          ∂halfFullKernel (actualAppendBare w))=G (appendedOppositeEdgeBare w)
      simp_rw [variablePortSymbol_append_last]
      change (∫⁻ r,g (appendedOppositeEdgeBare w,literalAppendedEdgeTriple w.1 w.2 r)
          ∂halfFullKernel (actualAppendBare w)) = _
      rw [← lintegral_map hProbe hM,hw]
    _ = ∫⁻ p,G p ∂clauseBareLaw := appendedOppositeEdgeBare_preserving.lintegral_comp hG
    _ = _ := (Measure.lintegral_compProd hg).symm

#print axioms actualLastPort_matches_edge
end Response.SATModel.EnergyBridge

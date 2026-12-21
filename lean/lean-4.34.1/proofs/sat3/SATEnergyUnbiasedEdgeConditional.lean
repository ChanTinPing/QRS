module

public import SATEnergyPhysicalAppendPalm
public import SATEnergyActualMarkedEdgeRoot
@[expose] public section

/-! The two directions of observing one distinguished physical clause
socket have the same actual selected marked law on the genuine joint
bare environment. This is the bridge used for Palm/Markovized words. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def appendedOppositeEdgeBare (w : WholeStar×WholeClauseHalf) : BareTriple :=
  (gatherStar w.1.swap,w.2)

theorem appendedOppositeEdgeBare_preserving :
    MeasurePreserving appendedOppositeEdgeBare (wholeStarLaw.prod wholeChildPrior.toMeasure) clauseBareLaw := by
  have h : MeasurePreserving gatherStar wholeStarLaw wholeBareLaw :=
    ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩
  have hs : MeasurePreserving (Prod.swap : WholeStar→WholeStar) wholeStarLaw wholeStarLaw :=
    Measure.measurePreserving_swap
  exact measurePreserving_pair (h.comp hs) (MeasurePreserving.id _)

theorem literalAppendedEdgeTriple_actual :
    ∀ᵐ w ∂wholeStarLaw.prod wholeChildPrior.toMeasure,
      Measure.map (literalAppendedEdgeTriple w.1 w.2) (halfFullKernel (actualAppendBare w)) =
      clauseLegalMeasure (appendedOppositeEdgeBare w) := by
  have hOld : ∀ᵐ p ∂clauseBareLaw,
    halfFullKernel p.1 = Measure.map (assembledHalf p.1)
      (ProbabilityTheory.cond (rawChildHistories p.1) (keptChildHistories p.1)) :=
    Measure.quasiMeasurePreserving_fst.ae actualHalf_cond_selected
  filter_upwards [actualAppendBare_quasiMeasurePreserving.ae actualHalf_cond_selected,
    actualAppendBare_quasiMeasurePreserving.ae decodeActualChildren_assembled_ae,
    appendedOppositeEdgeBare_preserving.quasiMeasurePreserving.ae hOld,
    appendedOppositeEdgeBare_preserving.quasiMeasurePreserving.ae clauseLegalMeasure_is_cond]
    with w hP hA hQ hK
  exact (literalAppendedEdgeTriple_law w.1 w.2 hQ hP hA).trans hK.symm

#print axioms appendedOppositeEdgeBare_preserving
#print axioms literalAppendedEdgeTriple_actual
end Response.SATModel.EnergyBridge

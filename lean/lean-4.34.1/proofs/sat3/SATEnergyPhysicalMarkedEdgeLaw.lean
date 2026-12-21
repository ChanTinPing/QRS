module

public import SATEnergyPhysicalEdgeStitch
@[expose] public section

/-! At a literally marked root socket, the two cavity sides meet under
exactly the original selected clause law. The reflection in the first
step is essential: the two cavity warning bits keep their physical signs.
This fixed-environment identity is used before the Poisson Palm average. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory
namespace Response.SATModel.EnergyBridge

theorem cond_univ_of_probability {X : Type} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] : ProbabilityTheory.cond ν Set.univ=ν := by
  simp [ProbabilityTheory.cond,measure_univ]

theorem restoreClause_from_deletedEdge (p : WholeStar) (e : WholeClauseHalf)
    (hq : halfFullKernel (gatherStar p.swap) =
      Measure.map (assembledHalf (gatherStar p.swap))
        (ProbabilityTheory.cond (rawChildHistories (gatherStar p.swap)) (keptChildHistories (gatherStar p.swap)))) :
    Measure.map (assembleDeletedEdge p)
      (ProbabilityTheory.cond
        ((rawChildHistories (gatherStar p.swap)).prod ((halfFullKernel e.1).prod (halfFullKernel e.2)))
        (deletedEdgeKeep p)) =
      ProbabilityTheory.cond
        (rawClauseKernel (gatherStar p.swap,e.1,e.2)) allFalseMarksᶜ := by
  let o := gatherStar p.swap
  let μ := rawChildHistories o
  let ν := (halfFullKernel e.1).prod (halfFullKernel e.2)
  let K := keptChildHistories o
  let F := assembleDeletedEdge p
  have hK : MeasurableSet K := keptChildHistories_measurable o
  have hF : Measurable F := assembleDeletedEdge_measurable p
  let C := allFalseMarksᶜ
  have hC : MeasurableSet C := allFalseMarks_measurable.compl
  change Measure.map F (ProbabilityTheory.cond (μ.prod ν) ((K×ˢ Set.univ)∩F⁻¹'C)) = _
  rw [← cond_cond_eq_cond_inter (hK.prod MeasurableSet.univ) (hF hC),← cond_map_to_report _ hF hC]
  rw [← cond_product_rect μ ν hK MeasurableSet.univ,cond_univ_of_probability ν]
  have hSplit : Measure.map F ((ProbabilityTheory.cond μ K).prod ν) =
      (Measure.map (assembledHalf o) (ProbabilityTheory.cond μ K)).prod ν := by
    change Measure.map (Prod.map (assembledHalf o) id) ((ProbabilityTheory.cond μ K).prod ν) = _
    rw [← Measure.map_prod_map _ _ (assembledHalf_measurable o) measurable_id,Measure.map_id]
  rw [hSplit,← hq,rawClauseKernel,Kernel.parallelComp_apply,Kernel.parallelComp_apply]

def literalAppendedEdgeTriple (p : WholeStar) (e : WholeClauseHalf) (r : MarkedPath) : MarkedTriple :=
  assembleDeletedEdge p
    (splitOppositeEdgeHistories p e (decodeActualChildren (gatherStar (appendOpposite p e)) r))

theorem literalAppendedEdgeTriple_measurable (p : WholeStar) (e : WholeClauseHalf) :
    Measurable (literalAppendedEdgeTriple p e) :=
  (assembleDeletedEdge_measurable p).comp ((splitOppositeEdgeHistories_preserving p e).measurable.comp
    (decodeActualChildren_measurable (gatherStar (appendOpposite p e))))

theorem literalAppendedEdgeTriple_law (p : WholeStar) (e : WholeClauseHalf)
    (hq : halfFullKernel (gatherStar p.swap) =
      Measure.map (assembledHalf (gatherStar p.swap))
        (ProbabilityTheory.cond (rawChildHistories (gatherStar p.swap)) (keptChildHistories (gatherStar p.swap))))
    (hP : halfFullKernel (gatherStar (appendOpposite p e)) =
      Measure.map (assembledHalf (gatherStar (appendOpposite p e)))
        (ProbabilityTheory.cond (rawChildHistories (gatherStar (appendOpposite p e))) (keptChildHistories (gatherStar (appendOpposite p e)))))
    (hA : decodeActualChildren (gatherStar (appendOpposite p e)) ∘ assembledHalf (gatherStar (appendOpposite p e))
      =ᵐ[rawChildHistories (gatherStar (appendOpposite p e))] id) :
    Measure.map (literalAppendedEdgeTriple p e) (halfFullKernel (gatherStar (appendOpposite p e))) =
      ProbabilityTheory.cond (rawClauseKernel (gatherStar p.swap,e.1,e.2)) allFalseMarksᶜ := by
  let q := gatherStar (appendOpposite p e)
  let μ := ProbabilityTheory.cond (rawChildHistories q) (keptChildHistories q)
  have hMap : Measure.map (decodeActualChildren q) (halfFullKernel q)=μ := by
    change halfFullKernel q=Measure.map (assembledHalf q) μ at hP
    rw [hP,Measure.map_map (decodeActualChildren_measurable q) (assembledHalf_measurable q),
      Measure.map_congr ((cond_absolutelyContinuous (μ:=rawChildHistories q) (s:=keptChildHistories q)).ae_le hA),
      Measure.map_id]
  change Measure.map ((assembleDeletedEdge p ∘ splitOppositeEdgeHistories p e) ∘ decodeActualChildren q)
    (halfFullKernel q) = _
  rw [← Measure.map_map ((assembleDeletedEdge_measurable p).comp
      (splitOppositeEdgeHistories_preserving p e).measurable) (decodeActualChildren_measurable q),
    hMap,← Measure.map_map (assembleDeletedEdge_measurable p) (splitOppositeEdgeHistories_preserving p e).measurable]
  change Measure.map (assembleDeletedEdge p) (Measure.map (splitOppositeEdgeHistories p e)
    (ProbabilityTheory.cond (rawChildHistories (gatherStar (appendOpposite p e)))
      (keptChildHistories (gatherStar (appendOpposite p e)))))=_
  rw [splitOppositeEdgeHistories_selected,restoreClause_from_deletedEdge p e hq]

#print axioms restoreClause_from_deletedEdge
#print axioms literalAppendedEdgeTriple_law
end Response.SATModel.EnergyBridge

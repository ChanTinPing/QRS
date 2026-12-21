module

public import SATEnergyActualChildDecodeProduct
public import SATEnergyActualReindexedMarkLaw
@[expose] public section

/-! Exact two physical reindexings of the selected variable child law.
These do not alter the measure by treating a selected neighbour as a
fresh Poisson draw. They preserve the same realized histories, including
the one marked occurrence and all unmarked positions. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def selectedPhysicalChildren (p : WholeStar) : Measure (ChildHistoryFamily (gatherStar p)) :=
  ProbabilityTheory.cond (rawChildHistories (gatherStar p)) (keptChildHistories (gatherStar p))

theorem actualHalf_selectedPhysicalChildren :
    ∀ᵐ p ∂wholeStarLaw,
      halfFullKernel (gatherStar p) = Measure.map (assembledHalf (gatherStar p)) (selectedPhysicalChildren p) := by
  exact (show MeasurePreserving gatherStar wholeStarLaw wholeBareLaw from
    ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩).quasiMeasurePreserving.ae actualHalf_cond_selected

theorem selectedChildren_reindex (p : WholeStar) (pi : Equiv.Perm (Fin p.1.1)) :
    Measure.map (oppReindexReports p pi) (selectedPhysicalChildren p) =
      selectedPhysicalChildren (reindexOppStar p pi) := by
  have he : oppReindexReports p pi ⁻¹' keptChildHistories (gatherStar (reindexOppStar p pi)) =
    keptChildHistories (gatherStar p) := by
    ext r
    exact oppReindex_kept p pi r default
  let mp := oppReindexReports_law p pi
  unfold selectedPhysicalChildren
  rw [← he,← cond_map_to_report _ mp.measurable (keptChildHistories_measurable _),mp.map_eq]

theorem selectedChildren_swapSigns (p : WholeStar) :
    Measure.map (swapStarChildReports p) (selectedPhysicalChildren p) =
      selectedPhysicalChildren p.swap := by
  have he : swapStarChildReports p ⁻¹' keptChildHistories (gatherStar p.swap) =
    keptChildHistories (gatherStar p) := by
    ext r
    change (rootArmCodesSafe _ true (childCodesAt _ 0 (swapStarChildReports p r)) ∨
      rootArmCodesSafe _ false (childCodesAt _ 0 (swapStarChildReports p r))) ↔
        (rootArmCodesSafe _ true (childCodesAt _ 0 r) ∨ rootArmCodesSafe _ false (childCodesAt _ 0 r))
    rw [swapStarArm_safe,swapStarArm_safe]
    exact or_comm
  let mp := swapStarChildReports_law p
  unfold selectedPhysicalChildren
  rw [← he,← cond_map_to_report _ mp.measurable (keptChildHistories_measurable _),mp.map_eq]

#print axioms actualHalf_selectedPhysicalChildren
#print axioms selectedChildren_reindex
#print axioms selectedChildren_swapSigns
end Response.SATModel.EnergyBridge

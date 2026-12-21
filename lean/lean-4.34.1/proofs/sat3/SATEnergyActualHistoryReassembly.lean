module

public import SATEnergyPhysicalHistoryReindex
public import SATEnergyActualSlotLayerAE
@[expose] public section

/-! Pulling back the same genuine child arrays through a port permutation
and back is exact. A selected actual variable history is almost surely
reassembled from those arrays, giving a reversible physical retention
map rather than an equality of only the pushed public law. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

theorem actualHalf_reassemble :
    ∀ᵐ p ∂wholeBareLaw,assembledHalf p ∘ decodeActualChildren p =ᵐ[halfFullKernel p] id := by
  filter_upwards [actualHalf_cond_selected,decodeActualChildren_assembled_ae] with p hS hD
  rw [hS]
  let F := assembledHalf p ∘ decodeActualChildren p
  have hM : MeasurableSet {r | F r=id r} :=
    (((assembledHalf_measurable p).comp (decodeActualChildren_measurable p)).eq measurable_id).setOf
  change ∀ᵐ r ∂Measure.map (assembledHalf p) (ProbabilityTheory.cond (rawChildHistories p) (keptChildHistories p)),F r=id r
  apply (ae_map_iff (assembledHalf_measurable p).aemeasurable hM).2
  filter_upwards [(cond_absolutelyContinuous (μ:=rawChildHistories p) (s:=keptChildHistories p)).ae_le hD] with r hr
  change decodeActualChildren p (assembledHalf p r)=r at hr
  change assembledHalf p (decodeActualChildren p (assembledHalf p r))=assembledHalf p r
  rw [hr]

theorem originalHistoryReindex_carriesSelectedWord (p : WholeStar) (e : WholeClauseHalf)
    (j : Fin (p.1.1+1)) (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) :
    let q := appendOpposite p e
    let π := (moveLastIndex j).symm
    namedRootClauseHit true j.val
      (assembledHalf (gatherStar (reindexOppStar q π)) (oppReindexReports q π r)) =
      namedRootClauseHit true p.1.1 (assembledHalf (gatherStar q) r) := by
  intro q π
  have h := namedHit_reindex q π r true j
  have he : oppReindexFin q π true j=Fin.last p.1.1 := by
    change (moveLastIndex j).symm j=Fin.last p.1.1
    apply (moveLastIndex j).injective
    rw [(moveLastIndex j).apply_symm_apply]
    exact (moveLastFun_at_last j).symm
  rw [he] at h
  exact h

#print axioms actualHalf_reassemble
#print axioms originalHistoryReindex_carriesSelectedWord
end Response.SATModel.EnergyBridge

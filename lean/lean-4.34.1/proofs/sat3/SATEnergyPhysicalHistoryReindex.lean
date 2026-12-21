module

public import SATEnergyPhysicalSelectedReindex
public import SATEnergyVariablePortMoveLast
@[expose] public section

/-! Re-indexing an already selected physical variable history means
reassembling its same original named descendants at the permuted
opposite-arm addresses. It does not independently resample descendants. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def actualHistoryReindex (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (r : MarkedPath) : MarkedPath :=
  assembledHalf (gatherStar (reindexOppStar p π)) (oppReindexReports p π (decodeActualChildren (gatherStar p) r))

theorem actualHistoryReindex_measurable (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) :
    Measurable (actualHistoryReindex p π) :=
  (assembledHalf_measurable _).comp ((oppReindexReports_law p π).measurable.comp (decodeActualChildren_measurable _))

theorem actualHistoryReindex_law (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (hp : halfFullKernel (gatherStar p)=Measure.map (assembledHalf (gatherStar p)) (selectedPhysicalChildren p))
    (hq : halfFullKernel (gatherStar (reindexOppStar p π))=
      Measure.map (assembledHalf (gatherStar (reindexOppStar p π))) (selectedPhysicalChildren (reindexOppStar p π)))
    (hd : decodeActualChildren (gatherStar p) ∘ assembledHalf (gatherStar p) =ᵐ[rawChildHistories (gatherStar p)] id) :
    Measure.map (actualHistoryReindex p π) (halfFullKernel (gatherStar p)) =
      halfFullKernel (gatherStar (reindexOppStar p π)) := by
  let q := reindexOppStar p π
  let A := assembledHalf (gatherStar p)
  let D := decodeActualChildren (gatherStar p)
  let P := oppReindexReports p π
  let B := assembledHalf (gatherStar q)
  let μ := selectedPhysicalChildren p
  have hDA : D ∘ A =ᵐ[μ] id :=
    (cond_absolutelyContinuous (μ:=rawChildHistories (gatherStar p)) (s:=keptChildHistories (gatherStar p))).ae_le hd
  rw [hp,hq]
  change Measure.map (B ∘ (P ∘ D)) (Measure.map A μ)=_
  rw [← Measure.map_map (assembledHalf_measurable _) ((oppReindexReports_law p π).measurable.comp
    (decodeActualChildren_measurable _)),← Measure.map_map (oppReindexReports_law p π).measurable
    (decodeActualChildren_measurable _),Measure.map_map (decodeActualChildren_measurable _) (assembledHalf_measurable _)]
  change Measure.map B (Measure.map P (Measure.map (D ∘ A) μ))=_
  rw [Measure.map_congr hDA,Measure.map_id]
  change Measure.map B (Measure.map (oppReindexReports p π) (selectedPhysicalChildren p))=_
  rw [selectedChildren_reindex]

theorem reindexOppStar_inverse (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) :
    reindexOppStar (reindexOppStar p π) π.symm=p := by
  apply Prod.ext
  · change (⟨p.1.1,(p.1.2 ∘ π) ∘ π.symm⟩ : CountedReport WholeClauseHalf)=p.1
    have h : (p.1.2 ∘ π) ∘ π.symm=p.1.2 := by funext j; simp
    rw [h]
  · rfl

#print axioms actualHistoryReindex_law
#print axioms reindexOppStar_inverse
end Response.SATModel.EnergyBridge

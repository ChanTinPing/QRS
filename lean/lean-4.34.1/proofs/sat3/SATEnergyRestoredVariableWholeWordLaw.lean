module

public import SATEnergyRestoredVariablePortLayer
public import SATEnergyActualSlotLayerAE
@[expose] public section

/-! The whole restored literal-variable word at a named original socket
has the true physical selected law at that socket. The conditional
law verifies both the bare order and the full marked history. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def orderedEdgeEnvironment (n : ℕ) (j : Fin (n+1)) (x : OldArmLayer (n+1)) :
    (WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf :=
  ((x.1 j,Fin.removeNth j x.1),x.2)

def removedPositiveInput (n : ℕ) (j : Fin (n+1)) (x : OldArmLayer (n+1)) : WholeStar×WholeClauseHalf :=
  (starFromLayer n (Fin.removeNth j x.1,x.2),x.1 j)

theorem orderedEdgeEnvironment_preserving (n : ℕ) (j : Fin (n+1)) :
    MeasurePreserving (orderedEdgeEnvironment n j) (positiveArmLayerLaw (n+1))
      ((wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure) :=
  measurePreserving_pair (piReport_chosenSlot wholeChildPrior.toMeasure j) (MeasurePreserving.id _)

set_option maxHeartbeats 1000000 in
theorem restoredLayerVarWorld_law (n : ℕ) (j : Fin (n+1)) :
    ∀ᵐ x ∂positiveArmLayerLaw (n+1),
      Measure.map (fun r=>restoredLayerVarWorld n j (orderedEdgeEnvironment n j x,r))
        (clauseLegalMeasure (appendedOppositeEdgeBare (removedPositiveInput n j x))) =
      Measure.map (Prod.mk (starFromLayer (n+1) x)) (halfFullKernel (gatherStar (starFromLayer (n+1) x))) := by
  let π := moveLastIndex j
  let P := fun b : WholeStar×WholeClauseHalf =>
    Measure.map (graftSelectedEdge b.1 b.2) (clauseLegalMeasure (appendedOppositeEdgeBare b)) =
      halfFullKernel (actualAppendBare b)
  have hG : ∀ᵐ x ∂positiveArmLayerLaw (n+1),P (removedPositiveInput n j x) :=
    (orderedEdgeEnvironment_preserving n j).quasiMeasurePreserving.ae
      (deletedInput_fromOrderedLayer_ae (P:=P) graftSelectedEdge_law n)
  filter_upwards [hG,fixedPhysicalLayer_ae' actualHalf_cond_selected (n+1),
    fixedPhysicalReorderedLayer_ae actualHalf_cond_selected π,
    fixedPhysicalReorderedLayer_ae decodeActualChildren_assembled_ae π] with x hGx hOrig hMove hDec
  let u := starFromLayer (n+1) x
  let b := removedPositiveInput n j x
  let v := appendOpposite b.1 b.2
  have hNew : reindexOppStar u π = v := movedSlot_is_appended n x.1 x.2 j
  have hBack : reindexOppStar v π.symm = u := by
    let F : Fin (n+1)→WholeClauseHalf := Fin.lastCases (x.1 j) (Fin.removeNth j x.1)
    have hh : (⟨n+1,x.1 ∘ π⟩ : CountedReport WholeClauseHalf) = ⟨n+1,F⟩ := congrArg Prod.fst hNew
    have hf : x.1 ∘ π = F := eq_of_heq (Sigma.mk.inj hh).2
    change ((⟨n+1,F ∘ π.symm⟩,x.2) : WholeStar) = u
    rw [← hf]
    exact reindexOppStar_inverse u π
  have h0 : halfFullKernel (gatherStar u)=Measure.map (assembledHalf (gatherStar u))
    (selectedPhysicalChildren u) := hOrig
  have h1 : halfFullKernel (gatherStar (reindexOppStar u π)) =
    Measure.map (assembledHalf (gatherStar (reindexOppStar u π))) (selectedPhysicalChildren (reindexOppStar u π)) := hMove
  rw [hNew] at h1
  have hD : decodeActualChildren (gatherStar (reindexOppStar u π)) ∘
      assembledHalf (gatherStar (reindexOppStar u π)) =ᵐ[rawChildHistories (gatherStar (reindexOppStar u π))] id := hDec
  rw [hNew] at hD
  have h2 : halfFullKernel (gatherStar (reindexOppStar v π.symm)) =
      Measure.map (assembledHalf (gatherStar (reindexOppStar v π.symm)))
        (selectedPhysicalChildren (reindexOppStar v π.symm)) := by rw [hBack]; exact h0
  have hR := actualHistoryReindex_law v π.symm h1 h2 hD
  have hh : Measure.map (graftSelectedEdge b.1 b.2) (clauseLegalMeasure (appendedOppositeEdgeBare b)) =
      halfFullKernel (gatherStar v) := hGx
  let D := graftSelectedEdge b.1 b.2
  let R := actualHistoryReindex v π.symm
  let W : MarkedPath → RootVariableWorld := Prod.mk (reindexOppStar v π.symm)
  have hF : (fun r=>restoredLayerVarWorld n j (orderedEdgeEnvironment n j x,r)) = (W ∘ R) ∘ D := by
    funext r
    rw [restoredLayerVarWorld_eq]
    rfl
  rw [hF]
  change Measure.map ((W ∘ R) ∘ D) (clauseLegalMeasure (appendedOppositeEdgeBare b)) =
    Measure.map (Prod.mk u) (halfFullKernel (gatherStar u))
  rw [← Measure.map_map (measurable_prodMk_left.comp (actualHistoryReindex_measurable v π.symm))
      (graftSelectedEdge_measurable _ _),hh,
    ← Measure.map_map measurable_prodMk_left (actualHistoryReindex_measurable v π.symm),hR]
  change Measure.map (Prod.mk (reindexOppStar v π.symm))
      (halfFullKernel (gatherStar (reindexOppStar v π.symm)))=_
  rw [hBack]

#print axioms restoredLayerVarWorld_law
end Response.SATModel.EnergyBridge

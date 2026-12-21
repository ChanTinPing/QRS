module

public import SATEnergyWholeStar
public import SATEnergyPoissonPhysicalRequest
@[expose] public section

/-!
# The actual Poisson-removed background is the literal bare half law

The independent remainder in the signed Poisson marking calculation is
the same complete bare half obtained by rebuilding the opposite-sign
list after deleting its marked occurrence. The unchanged same-sign
list is retained with its actual Poisson law.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.SATModel Response.ER
namespace Response.SATModel.EnergyBridge

def reconstructBareOpp (k : ℕ) (p : (Fin k → WholeClauseHalf) × CountedReport WholeClauseHalf) :
    WholeHalf :=
  gatherStar (⟨k,p.1⟩,p.2)

theorem reconstructBareOpp_measurable (k : ℕ) : Measurable (reconstructBareOpp k) :=
  gatherStar_measurable.comp ((measurable_sigma_mk_of k).prodMap measurable_id)

theorem reconstructBareOpp_layer (k : ℕ) :
    (remainingLaw wholeChildPrior.toMeasure wholeStarArm.toMeasure reconstructBareOpp k).toMeasure =
      Measure.map gatherStar ((arityLayer wholeChildPrior k).toMeasure.prod wholeStarArm.toMeasure) := by
  let root := Prod.map (Sigma.mk (β := fun k : ℕ => Fin k → WholeClauseHalf) k)
    (id : CountedReport WholeClauseHalf → CountedReport WholeClauseHalf)
  have hm : Measurable root := (measurable_sigma_mk_of k).prodMap measurable_id
  change Measure.map (gatherStar ∘ root) ((piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure) = _
  rw [← Measure.map_map gatherStar_measurable hm]
  apply congrArg (Measure.map gatherStar)
  unfold root
  rw [← Measure.map_prod_map _ _ (measurable_sigma_mk_of k) measurable_id,Measure.map_id]
  rfl

theorem wholeBare_reconstructed_Poisson :
    (Response.SAT.poissonMix Boundary.rate
      (remainingLaw wholeChildPrior.toMeasure wholeStarArm.toMeasure reconstructBareOpp)).toMeasure =
      wholeBareLaw := by
  rw [← wholeStar_builds_bareLaw]
  let c := fun k => ENNReal.ofReal (poissonMass (max Boundary.rate 0) k)
  change Measure.sum (fun k => c k • (remainingLaw wholeChildPrior.toMeasure wholeStarArm.toMeasure
    reconstructBareOpp k).toMeasure) =
      Measure.map gatherStar (wholeStarArm.toMeasure.prod wholeStarArm.toMeasure)
  simp_rw [reconstructBareOpp_layer]
  have hex : wholeStarArm.toMeasure =
      Measure.sum (fun k => c k • (arityLayer wholeChildPrior k).toMeasure) := rfl
  have hp :
      wholeStarArm.toMeasure.prod wholeStarArm.toMeasure =
        Measure.sum (fun k => c k • ((arityLayer wholeChildPrior k).toMeasure.prod wholeStarArm.toMeasure)) := by
    calc
      _ = (Measure.sum (fun k => c k • (arityLayer wholeChildPrior k).toMeasure)).prod wholeStarArm.toMeasure :=
        congrArg (fun m => m.prod wholeStarArm.toMeasure) hex
      _ = _ := by rw [Measure.prod_sum_left]; simp_rw [Measure.prod_smul_left]
  rw [hp,Measure.map_sum gatherStar_measurable.aemeasurable]
  simp_rw [Measure.map_smul _ gatherStar_measurable.aemeasurable]

namespace NorthRoundState

theorem physicalBare_AV_request_from_local_cover (T : NorthRoundState WholeHalf)
    (G : WholeHalf → ℝ) (hG : Measurable G) (hg : ∀ p,G p ∈ Set.Icc 0 (T.C p))
    {δ : ℝ} (hδ : 0 ≤ δ) (cal : T.Calibrated wholeBareLaw)
    (cover : ∀ k (a : Fin k → WholeClauseHalf) e,
      T.witness (reconstructBareOpp k (a,e))*G (reconstructBareOpp k (a,e)) ≤
        (δ/2)*(T.witness (reconstructBareOpp k (a,e))*T.C (reconstructBareOpp k (a,e)))+
        conditionalListMark (fun j z => T.twoMarks G (reconstructBareOpp j (z.2,e),z.1)) k a) :
    (∫ s,G s ∂wholeBareLaw) ≤ δ/(2*(1-(97/100:ℝ))) :=
  T.actual_AV_request_from_poisson_cover G wholeBareLaw wholeStarArm.toMeasure hG hg hδ cal
    reconstructBareOpp reconstructBareOpp_measurable wholeBare_reconstructed_Poisson cover
end NorthRoundState

#print axioms wholeBare_reconstructed_Poisson
#print axioms NorthRoundState.physicalBare_AV_request_from_local_cover
end Response.SATModel.EnergyBridge
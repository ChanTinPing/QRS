module

public import SATEnergyVariableWordBitsShallow
public import SATEnergyGroupedPhysicalClauseProduct
public import SATEnergyVariablePortReindexBits
@[expose] public section

/-! The clause hit bits recovered from the native public word are exactly the
coordinates of d427's true decoded child vector, under the same `halfFullKernel`.
They are not newly drawn child warnings. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

theorem actualNativeLocalHits_are_decodedClauseBits :
    ∀ᵐ p ∂wholeStarLaw,∀ᵐ r ∂halfFullKernel (gatherStar p),
      ∀ c : PhysicalClauseIndex (gatherStar p),
        groupedWarningBits (gatherStar p) (decodeActualClauseReports (gatherStar p) r) c =
        nativeLocalHit (p,r) c.1 c.2.val := by
  have hPres : MeasurePreserving gatherStar wholeStarLaw wholeBareLaw :=
    ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩
  filter_upwards [actualHalf_selectedPhysicalChildren,
    hPres.quasiMeasurePreserving.ae decodeActualChildren_assembled_ae] with p hLaw hInv
  let q := gatherStar p
  let test := fun r : MarkedPath=> ∀ c : PhysicalClauseIndex q,
    groupedWarningBits q (decodeActualClauseReports q r) c = nativeLocalHit (p,r) c.1 c.2.val
  have hMeas : MeasurableSet {r | test r} := by
    apply (Measurable.forall (fun c : PhysicalClauseIndex q => ?_)).setOf
    have hL := (measurable_pi_apply c).comp ((groupedWarningBits_measurable q).comp
      (decodeActualClauseReports_measurable q))
    have hR : Measurable (fun r=>nativeLocalHit (p,r) c.1 c.2.val) := by
      have h := (namedRootClauseHit_measurable c.1 c.2.val)
      have hi : c.2.val<(originalSignArm p c.1).1 := by
        rcases c with ⟨s,j⟩
        cases s <;> exact j.isLt
      simpa only [nativeLocalHit,ite_eq_left hi] using h
    exact hL.eq hR
  change ∀ᵐ r ∂halfFullKernel q,test r
  rw [hLaw]
  apply (ae_map_iff (assembledHalf_measurable q).aemeasurable hMeas).2
  filter_upwards [(ProbabilityTheory.cond_absolutelyContinuous (μ:=rawChildHistories q) (s:=keptChildHistories q)).ae_le hInv]
    with x hx
  change decodeActualChildren q (assembledHalf q x)=x at hx
  intro c
  rcases c with ⟨s,j⟩
  have hi : j.val<(originalSignArm p s).1 := by cases s <;> exact j.isLt
  change groupedWarningBits q (decodeActualClauseReports q (assembledHalf q x)) ⟨s,j⟩ =
    nativeLocalHit (p,assembledHalf q x) s j.val
  rw [decodeActualClauseReports,hx,nativeLocalHit,ite_eq_left hi]
  exact (namedHit_assembled p x s j).symm

#print axioms actualNativeLocalHits_are_decodedClauseBits
end Response.SATModel.EnergyBridge

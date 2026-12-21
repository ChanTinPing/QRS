module

public import SATEnergyActualPoissonAE
@[expose] public section

/-!
# Transfer almost-sure true-kernel assertions to every fixed Poisson layer

The law on each fixed positive-rate arity layer is absolutely
continuous with respect to the actual whole bare law. This permits
the physical marked-slot comparison at each degree without
postulating valid arbitrary exceptional versions on that layer.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem positivePhysicalPoissonWeight (k : ℕ) :
    0 < ENNReal.ofReal (poissonMass (max Boundary.rate 0) k) := by
  apply ENNReal.ofReal_pos.mpr
  unfold poissonMass
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos (lt_max_of_lt_left Boundary.rate_pos) _)) (by positivity)

theorem genuineLayer_absoluteContinuous (k : ℕ) :
    (remainingLaw wholeChildPrior.toMeasure wholeStarArm.toMeasure reconstructBareOpp k).toMeasure ≪ wholeBareLaw := by
  intro E hE
  rw [← wholeBare_reconstructed_Poisson] at hE
  change (Measure.sum (fun k => ENNReal.ofReal (poissonMass (max Boundary.rate 0) k) •
    (remainingLaw wholeChildPrior.toMeasure wholeStarArm.toMeasure reconstructBareOpp k).toMeasure)) E = 0 at hE
  let c := fun k => ENNReal.ofReal (poissonMass (max Boundary.rate 0) k)
  let M := fun k => (remainingLaw wholeChildPrior.toMeasure wholeStarArm.toMeasure reconstructBareOpp k).toMeasure
  have hle : c k • M k ≤ Measure.sum (fun k => c k • M k) := Measure.le_sum (fun k => c k • M k) k
  have he : c k * M k E = 0 := le_antisymm ((hle E).trans_eq hE) bot_le
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (positivePhysicalPoissonWeight k))

theorem fixedPhysicalLayer_ae {P : WholeHalf → Prop} (hm : MeasurableSet {p | P p})
    (h : ∀ᵐ p ∂wholeBareLaw,P p) (k : ℕ) :
    ∀ᵐ x ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure,P (reconstructBareOpp k x) := by
  have he : ∀ᵐ p ∂(remainingLaw wholeChildPrior.toMeasure wholeStarArm.toMeasure reconstructBareOpp k).toMeasure,P p :=
    ae_iff.mpr (genuineLayer_absoluteContinuous k (ae_iff.mp h))
  change ∀ᵐ p ∂Measure.map (reconstructBareOpp k)
      ((piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure),P p at he
  exact (ae_map_iff (reconstructBareOpp_measurable k).aemeasurable hm).mp he

#print axioms fixedPhysicalLayer_ae
end Response.SATModel.EnergyBridge

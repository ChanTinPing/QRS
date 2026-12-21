module

public import SATEnergyActualClockBanks
@[expose] public section

/-!
# Add independent labels after an actual conditional selection

A measurable local event forces the selection if its marked
projection lies in the keep-set. Its true conditional probability is
then precisely its original probability divided by the physical
normalizer, even when the event also inspects independent labels.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory
namespace Response.SATModel.EnergyBridge

section Kept
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  (K : Kernel A B) [IsMarkovKernel K] (ν : Measure C) [IsProbabilityMeasure ν]
  {keep : Set B} (hKeep : MeasurableSet keep) (p : A) (hp : K p keep ≠ 0)
  {S : Set (B × C)} (hm : MeasurableSet S) (hS : S ⊆ keep ×ˢ (Set.univ : Set C))

include hp hm hS in
theorem keepWithLabels_mass :
    ((keepKernel K keep hKeep p).prod ν) S = ((K p).prod ν) S / K p keep := by
  change ((if K p keep = 0 then K p else (K p keep)⁻¹ • (K p).restrict keep).prod ν) S = _
  rw [ite_eq_right hp,Measure.prod_apply hm,lintegral_smul_measure,← Measure.prod_apply hm,
    Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply hm,Set.inter_eq_left.mpr hS,
    div_eq_mul_inv,smul_eq_mul,mul_comm]
end Kept

section Triple
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (μ₀ μ₁ μ₂ : Measure A) (ν : Measure B)
  [SFinite μ₀] [SFinite μ₁] [SFinite μ₂] [SFinite ν]

theorem labelTriple_regroup :
    MeasurePreserving (fun x : (A × A × A) × (B × B × B) =>
        ((x.1.1,x.2.1),(x.1.2.1,x.2.2.1),(x.1.2.2,x.2.2.2)))
      ((μ₀.prod (μ₁.prod μ₂)).prod (ν.prod (ν.prod ν)))
      ((μ₀.prod ν).prod ((μ₁.prod ν).prod (μ₂.prod ν))) := by
  have h := @measurePreserving_exchange A (A × A) B (B × B) _ _ _ _
    μ₀ (μ₁.prod μ₂) ν (ν.prod ν) _ _ _ _
  have g := measurePreserving_pair (MeasurePreserving.id (μ₀.prod ν))
    (@measurePreserving_exchange A A B B _ _ _ _ μ₁ μ₂ ν ν _ _ _ _)
  exact g.comp h
end Triple

#print axioms keepWithLabels_mass
#print axioms labelTriple_regroup
end Response.SATModel.EnergyBridge

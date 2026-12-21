module

public import SATEnergyMarkedRelayThreeInputs
public import SATEnergyActualNorthState
@[expose] public section

/-!
# The genuinely available false sibling has mass exactly X + q

The two acceptable cases are disjoint: an old hard false mark and a
genuinely soft site already assigned false before this round. The
latter reads the same clock report and cannot be charged if unset.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem hardFalseOldFalse_disjoint (i : Fin 3) (t : ℕ) :
    Disjoint ((fun x : MarkAndLabels => rootWarning x.1) ⁻¹' {true}) (actualOldFalseEvent i t) := by
  apply Set.disjoint_left.mpr
  intro x hf hq
  have hw : rootWarning x.1 = true := hf
  have hh : isolatedHardRead i x.1 = some false :=
    (isolatedHard_matches i x).symm.trans ((isolatedHard_false i (buildIsolatedHalf x)).mpr hw)
  have hs : isolatedHardRead i x.1 = none := hq.1
  rw [hh] at hs
  cases hs

theorem rawRootBootFalse_exact (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,
      ((physicalRoundInput δ) p (actualBootFalseEvent i t)).toReal = (p 0).val + rawRootOldFalse δ i t p := by
  filter_upwards [halfFullKernel_root_mass] with p hp
  let μ := (physicalRoundInput δ) p
  rw [actualBootFalseEvent,measure_union (hardFalseOldFalse_disjoint i t)
    (actualOldFalseEvent_measurable i t),
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  have he : ((fun x : MarkAndLabels => rootWarning x.1) ⁻¹' {true}) =
      (rootWarning ⁻¹' {true}) ×ˢ (Set.univ : Set HalfClockLabels) := by ext x; simp
  rw [he]
  change (μ ((rootWarning ⁻¹' {true}) ×ˢ (Set.univ : Set HalfClockLabels))).toReal +
    rawRootOldFalse δ i t p = _
  unfold μ physicalRoundInput
  rw [Kernel.prod_apply,Kernel.const_apply,Measure.prod_prod,measure_univ,mul_one,hp,
    ENNReal.toReal_ofReal (p 0).property.1]

theorem actualNorth_field_eq (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,(actualNorthRound δ i t).U p = (p 0).val := by
  filter_upwards [validRoundEnv_ae δ i] with p hp
  change fieldU (if validRoundEnv δ i p then trueRoundA p else 1)
    (if validRoundEnv δ i p then trueRoundD p else 1) = (p 0).val
  rw [ite_eq_left hp,ite_eq_left hp]
  exact (congrArg Subtype.val (hp.1.1 0)).symm

theorem actualNorthBootFalse_exact (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,
      ((physicalRoundInput δ) p (actualBootFalseEvent i t)).toReal =
        (actualNorthRound δ i t).U p+(actualNorthRound δ i t).oldFalse p := by
  filter_upwards [rawRootBootFalse_exact δ i t,validRoundEnv_ae δ i,actualNorth_field_eq δ i t] with p hb hp hU
  rw [hb,hU]
  change _ = (p 0).val + (if validRoundEnv δ i p then rawRootOldFalse δ i t p else 0)
  rw [ite_eq_left hp]

#print axioms rawRootBootFalse_exact
#print axioms actualNorth_field_eq
#print axioms actualNorthBootFalse_exact
end Response.SATModel.EnergyBridge

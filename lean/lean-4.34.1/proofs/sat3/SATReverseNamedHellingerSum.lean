module

public import SATReverseNamedHellinger
public import SATEnergyTrueShapeVariance
@[expose] public section

/-! Same true shape, exactly one fresh independent leaf, no
re-sampling inside the retained tree. This is the paired-layer part
of the summable response needed in XXV (3). -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Finset MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def actualNamedPairedResample (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ y, ∑' s : BareShape n,actualShapeMass n s *
    (∫⁻ v,∑ l,ENNReal.ofReal (bernRootSq (windowField n (fixedWindow n s v)).val
      (windowField n (fixedWindow n s (Function.update v l y))).val) ∂fixedFrontier n s)
    ∂Boundary.prior.toMeasure

theorem literalHellingerPay_measurable (n : ℕ) (y : UnitInterval) :
    Measurable (literalHellingerPay n y) := by
  let e := fun s : LiteralOuterSpine n => toConditionalSpine n (literalSpineReverse n s)
  have he : Measurable e := (toConditionalSpine_preserving n).measurable.comp
    (literalSpineReverse_preserves n).measurable
  let P := UnitInterval×LiteralOuterSpine n
  have h1 : Measurable (fun p : P => (spineOut n p.1 (e p.2)).val) :=
    measurable_subtypeVal.comp ((spineOut_measurable n).comp
      (measurable_fst.prodMk (he.comp measurable_snd)))
  have h2 : Measurable (fun p : P => (spineOut n y (e p.2)).val) :=
    measurable_subtypeVal.comp ((spineOut_measurable n).comp
      (measurable_const.prodMk (he.comp measurable_snd)))
  apply literalSpineRead_measurable
  change Measurable (fun p : P => ENNReal.ofReal (bernRootSq (spineOut n p.1 (e p.2)).val
    (spineOut n y (e p.2)).val))
  unfold bernRootSq
  fun_prop

theorem actualNamedPairedResample_eq (n : ℕ) :
    actualNamedPairedResample n=actualPairedResample n := by
  unfold actualNamedPairedResample actualPairedResample
  apply lintegral_congr
  intro y
  rw [physical_shape_budget (literalHellingerPay n y) (literalHellingerPay_measurable n y)]
  simp only [literalHellingerPay_named]

theorem actualNamedPairedResample_summable :
    Summable (fun n => (actualNamedPairedResample n).toReal) := by
  simpa only [actualNamedPairedResample_eq] using actualPairedResample_square_summable

#print axioms actualNamedPairedResample_eq
#print axioms actualNamedPairedResample_summable
end Response.SATModel.ReverseReport


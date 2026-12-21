module

public import Response.SAT.Cohere
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)

def byWeight {X : Type} [MeasurableSpace X] (P : Measure X) (w : X → ℝ) :=
  P.withDensity (fun p => ENNReal.ofReal (w p))

theorem weighted {X : Type} [MeasurableSpace X] (P : Measure X) {w : X → ℝ}
    (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (g : X → ℝ) :
    (∫ x, g x ∂byWeight P w) = ∫ x, w x * g x ∂P := by
  rw [byWeight,integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

variable {ρ σ : Law} {μ ν : ChannelLaw}
variable {f : UnitInterval → UnitInterval → UnitInterval}

def before (p : Input × Input) : Input := (p.1.1,p.2.1)
def after (p : Input × Input) : Input := (p.1.2,p.2.2)
def applyVal (f : UnitInterval → UnitInterval → UnitInterval) (p : Input) := (f p.1 p.2).val

theorem weighted_push (hm : Calibrated ρ μ) (hn : Calibrated σ ν)
    (hf : Continuous (Function.uncurry f)) (ha : AffinePair f) :
    (byWeight (coupled μ ν) (applyVal f ∘ after)).map before =
      byWeight (independent ρ σ) (applyVal f) := by
  have hv : Continuous (applyVal f) := continuous_subtypeVal.comp hf
  have hw : Continuous (applyVal f ∘ after) := hv.comp (by unfold after; fun_prop)
  have hb : Continuous before := by unfold before; fun_prop
  have : IsFiniteMeasure (byWeight (coupled μ ν) (applyVal f ∘ after)) :=
    isFiniteMeasure_withDensity_ofReal (compact_int hw).2
  have : IsFiniteMeasure (byWeight (independent ρ σ) (applyVal f)) :=
    isFiniteMeasure_withDensity_ofReal (compact_int hv).2
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hg : Continuous (fun p => g p) := g.continuous
  rw [integral_map_of_stronglyMeasurable hb.measurable hg.stronglyMeasurable,
    weighted _ hw.measurable (fun p => (f _ _).property.1),
    weighted _ hv.measurable (fun p => (f _ _).property.1)]
  exact calibrated_pair hm hn hf ha hg
theorem projection (hm : Calibrated ρ μ) (hn : Calibrated σ ν)
    (hf : Continuous (Function.uncurry f)) (ha : AffinePair f)
    {g : Input → ℝ} (hg : Measurable g) :
    (∫ p, applyVal f (after p) * g (before p) ∂coupled μ ν) =
      ∫ p, applyVal f p * g p ∂independent ρ σ := by
  have hv : Continuous (applyVal f) := continuous_subtypeVal.comp hf
  have hw : Continuous (applyVal f ∘ after) := hv.comp (by unfold after; fun_prop)
  have hb : Continuous before := by unfold before; fun_prop
  have hh := congrArg (fun P : Measure Input => ∫ x, g x ∂P) (weighted_push hm hn hf ha)
  rw [integral_map_of_stronglyMeasurable hb.measurable hg.stronglyMeasurable,
    weighted _ hw.measurable (fun p => (f _ _).property.1),
    weighted _ hv.measurable (fun p => (f _ _).property.1)] at hh
  exact hh
end Response.SAT


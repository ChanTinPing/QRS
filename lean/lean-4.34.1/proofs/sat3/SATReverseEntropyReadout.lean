module

public import SATReverseEntropyReference
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
@[expose] public section

/-! Finite entropy survives deterministic readout, including
a.e. aliases on an actual observed native variable. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory
namespace Response.SATModel.ReverseReport

def countableEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) : ℝ≥0∞ :=
  ∑' x,countableInformation (μ {x})

theorem countableEntropy_eq_lintegral {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (μ : Measure X) :
    countableEntropy μ = ∫⁻ x,ENNReal.ofReal (-Real.log (μ {x}).toReal) ∂μ := by
  rw [lintegral_countable']
  simp only [countableEntropy,countableInformation,mul_comm]

theorem countable_length_lintegral {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (μ : Measure X) (length : X→ℕ) :
    (∑' x, μ {x} * ↑(length x)) = ∫⁻ x,(length x:ℝ≥0∞) ∂μ := by
  rw [lintegral_countable']
  simp_rw [mul_comm]

theorem ae_positive_atomic_mass {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (μ : Measure X) :
    ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
  rw [ae_iff,measure_null_iff_singleton]
  intro x hx
  · exact not_not.mp hx
  · exact Set.to_countable _

theorem countableEntropy_map_le {X Y : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [Countable Y]
    [MeasurableSingletonClass Y] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→Y}
    (hf : Measurable f) :
    countableEntropy (μ.map f)≤countableEntropy μ := by
  rw [countableEntropy_eq_lintegral,countableEntropy_eq_lintegral,
    lintegral_map (measurable_of_countable _) hf]
  apply lintegral_mono_ae
  filter_upwards [ae_positive_atomic_mass μ] with x hx
  have hle : μ {x} ≤ μ.map f {f x} := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    apply measure_mono
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    rfl
  have hq : μ.map f {f x}≠∞ := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    exact measure_ne_top _ _
  exact ENNReal.ofReal_le_ofReal (neg_le_neg
    (Real.log_le_log (ENNReal.toReal_pos hx (measure_ne_top _ _)) (ENNReal.toReal_mono hq hle)))

theorem countableEntropy_finite_of_code {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] (length : X→ℕ)
    (hK : (∑' x,referenceBinaryLength (length x))≠∞)
    (hMean : (∫⁻ x,(length x:ℝ≥0∞) ∂μ)≠∞) : countableEntropy μ≠∞ :=
  countableInformation_finite_of_binary_length (fun x=>μ {x}) (fun _=>prob_le_one) length
    hK (by rwa [countable_length_lintegral])

#print axioms countableEntropy_map_le
#print axioms countableEntropy_finite_of_code
end Response.SATModel.ReverseReport


module

public import SATReverseLiftValue
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {J Q : Type} [MeasurableSpace Q]

def readWeight (w : J → ℝ≥0∞) (q : CompactPosterior J) :=
  ∑' j, w j * (compactPosteriorCoeff j q : ℝ≥0∞)

theorem readWeight_meas [Countable J] (w : J → ℝ≥0∞) :
    Measurable (readWeight w) :=
  Measurable.tsum fun j=>measurable_const.mul
    (ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable)

theorem readWeight_mono {w v : J → ℝ≥0∞} (h : ∀ j,v j ≤ w j) (q : CompactPosterior J) :
    readWeight v q ≤ readWeight w q :=
  (_root_.tsum_le_tsum (α := ENNReal)) fun j=>mul_le_mul_left (h j) _

theorem readWeight_cap {w : J → ℝ≥0∞} {u : ℝ≥0∞} (h : ∀ j,w j ≤ u)
    (q : CompactPosterior J) : readWeight w q ≤ u := by
  refine (readWeight_mono h q).trans ?_
  rw [readWeight,ENNReal.tsum_mul_left]
  exact mul_le_of_le_one_right bot_le (compactPosterior_total_le q)

def ratio (x y : ℝ≥0∞) : UnitInterval :=
  ⟨min 1 (y/x).toReal,le_min zero_le_one ENNReal.toReal_nonneg,min_le_left _ _⟩

theorem ratio_spec {x y : ℝ≥0∞} (h : y ≤ x) (hx : x ≠ ∞) :
    x * ENNReal.ofReal (ratio x y).val = y := by
  by_cases h₀ : x = 0
  · rw [h₀,zero_mul,nonpos_iff_eq_zero.mp (h.trans_eq h₀)]
  have hy := ENNReal.div_ne_top ((lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hx)).ne) h₀
  have hl : y/x ≤ 1 := (ENNReal.div_le_iff h₀ hx).mpr (h.trans_eq (one_mul x).symm)
  have hf := ENNReal.toReal_mono ENNReal.one_ne_top hl
  rw [ENNReal.toReal_one] at hf
  rw [ratio]
  simp only [min_eq_right hf,ENNReal.ofReal_toReal hy]
  exact ENNReal.mul_div_cancel h₀ hx

def action (w v : J → ℝ≥0∞) (q : CompactPosterior J) :=
  ratio (readWeight w q) (readWeight v q)

theorem action_meas [Countable J] (w v : J → ℝ≥0∞) :
    Measurable (action w v) :=
  (measurable_const.min ((readWeight_meas v).div (readWeight_meas w)).ennreal_toReal).subtype_mk

theorem action_rate [Countable J] {w v : J → ℝ≥0∞} {u : ℝ≥0∞}
    (hu : u ≠ ∞) (hw : ∀ j,w j ≤ u) (hv : ∀ j,v j ≤ w j)
    (μ : Measure Q) {f : Q → CompactPosterior J} (hf : Measurable f) :
    rateMeasure (μ.withDensity (readWeight w ∘ f)) (action w v ∘ f) =
      μ.withDensity (readWeight v ∘ f) := by
  rw [rateMeasure,← withDensity_mul μ ((readWeight_meas w).comp hf)
    (((action_meas w v).comp hf).subtypeVal.ennreal_ofReal)]
  exact congrArg _ (funext fun x=>ratio_spec (readWeight_mono hv (f x))
    (ne_top_of_le_ne_top hu (readWeight_cap hw (f x))))

#print axioms action_rate
end Response.SATModel.ReverseReport.Cavity

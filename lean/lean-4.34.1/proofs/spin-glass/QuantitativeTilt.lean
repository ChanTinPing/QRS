module

public import PowerTilt
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-! # The threshold corollary and the logarithmic rate of linear positivity -/

namespace QuantitativeTilt
open MeasureTheory Filter Real BorelTilt PowerTilt
open FiniteField (std)
open scoped Asymptotics
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

private theorem event_le_neg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    event ε t ≤ max (-t) 0 / ε := by
  unfold event
  split_ifs with h
  · rw [le_div_iff₀ hε]
    exact le_trans (by linarith : 1*ε ≤ -t) (le_max_left _ _)
  · exact div_nonneg (le_max_right _ _) hε.le

theorem threshold_point (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v : ℝ) {ε : ℝ} (hε : 0 < ε) (x : I → ℝ) :
    pair μ A v x (event ε) ≤ pair μ A v x (fun t => max (-t) 0) / ε := by
  let w (z : Ω × Ω) := density μ A v x z.1 * density μ A v x z.2
  let F (z : Ω × Ω) := w z * event ε (overlap (A z.1) (A z.2))
  have hw (u : Ω) : 0 ≤ density μ A v x u :=
    div_nonneg (exp_pos _).le (partition_pos hA hb v x).le
  have hw' (z : Ω × Ω) : 0 ≤ w z := mul_nonneg (hw _) (hw _)
  have hp (z : Ω × Ω) : 0 ≤ F z :=
    mul_nonneg (hw' z) (by unfold event; split <;> norm_num)
  have hm : Measurable F := by
    have := event_meas ε
    unfold F w density weight overlap
    fun_prop
  have hi := (integrable_replicas hA hb v x
    (f := fun t => max (-t) 0) (by fun_prop)).div_const ε
  have hu (z : Ω × Ω) : F z ≤ w z * max (-overlap (A z.1) (A z.2)) 0 / ε := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (event_le_neg hε _) (hw' _)
  have hj := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp z)]; exact hu z)
  unfold pair
  rw [← integral_div]
  exact integral_mono hj hi hu

theorem threshold (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    (∫ x, pair μ A v x (fun t => if t ≤ -ε then 1 else 0) ∂std I) ≤ Scales.D v / ε := by
  obtain ⟨_,hint,h⟩ := BorelTilt.positive_full hA hb hv
  have hi := hint.div_const ε
  have hu := threshold_point hA hb v hε
  have hj := hi.mono' (pair_event_meas (μ := μ) hA v ε).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (event_range hA hb v ε x).1]
      exact hu x)
  refine (integral_mono hj hi hu).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right h hε.le

theorem logarithmic {v : ℝ} (h : 32 ≤ log v) :
    0 ≤ Scales.D v ∧ Scales.D v ≤ 25 * (log (log v) / log v) := by
  have hu : 1 ≤ log (log v) :=
    (le_log_iff_exp_le (by linarith : 0 < log v)).mpr (by linarith [exp_one_lt_d9])
  rw [Scales.D, ite_eq_right (not_lt.mpr h), ← mul_div_assoc]
  exact ⟨le_min zero_le_one (div_nonneg (by linarith) (by linarith)),
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) (by linarith))⟩

theorem rate : Scales.D =O[atTop] (fun v => log (log v) / log v) := by
  refine Asymptotics.IsBigO.of_bound 25 ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 32)] with v h
  have hh := logarithmic h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.1]
  exact hh.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end
end QuantitativeTilt

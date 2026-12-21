module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-!
# The true independent sibling law multiplies the relay series moments

A product expression tested on independently sampled branches is
integrated in its actual order. Geometric nonnegative weights justify
both interchanges with the exact infinite series. This avoids a
history-independence assumption: the only independence here is the
specified bare off-path branch versus the fresh sibling.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Filter

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integral_bounded_series (f : ℕ → X → ℝ) (a : ℕ → ℝ)
    (hf : ∀ n, Measurable (f n)) (hs : Summable a)
    (hb : ∀ n x, ‖f n x‖ ≤ a n) :
    (∫ x, ∑' n, f n x ∂μ) = ∑' n, ∫ x, f n x ∂μ := by
  have hi (n : ℕ) : Integrable (f n) μ :=
    (integrable_const (a n)).mono' (hf n).aestronglyMeasurable (Eventually.of_forall (hb n))
  have hsum : Summable (fun n => ∫ x, ‖f n x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) hs
    exact (integral_mono (hi n).norm (integrable_const _) (hb n)).trans_eq (by simp)
  exact (integral_tsum_of_summable_integral_norm hi hsum).symm

theorem integrate_independent_series (P : ℕ → X → ℝ) (Q : ℕ → Y → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 1) (hP : ∀ n, Measurable (P n)) (hQ : ∀ n, Measurable (Q n))
    (hPb : ∀ n x, P n x ∈ Set.Icc 0 1) (hQb : ∀ n y, Q n y ∈ Set.Icc 0 1) :
    (∫ x, ∫ y, ∑' n, P n x * Q n y * t^n ∂ν ∂μ) =
      ∑' n, (∫ x, P n x ∂μ)*(∫ y, Q n y ∂ν)*t^n := by
  let q := fun n => ∫ y, Q n y ∂ν
  have hs := (hasSum_geometric_of_lt_one ht.1 ht.2).summable
  have hq (n : ℕ) : q n ∈ Set.Icc 0 1 := by
    have hm : Integrable (Q n) ν := (integrable_const (1:ℝ)).mono' (hQ n).aestronglyMeasurable
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hQb n y).1]
        exact (hQb n y).2))
    exact ⟨integral_nonneg (fun y => (hQb n y).1),
      (integral_mono hm (integrable_const _) (fun y => (hQb n y).2)).trans_eq (by simp)⟩
  have hle (p r : ℝ) (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (n : ℕ) :
      ‖p*r*t^n‖ ≤ t^n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hp.1 hr.1) (pow_nonneg ht.1 _))]
    exact mul_le_of_le_one_left (pow_nonneg ht.1 _) ((mul_le_of_le_one_right hp.1 hr.2).trans hp.2)
  have hinner (x : X) :
      (∫ y, ∑' n, P n x * Q n y * t^n ∂ν) = ∑' n, P n x*q n*t^n := by
    rw [integral_bounded_series ν _ _ (fun n => ((hQ n).const_mul _).mul_const _) hs
      (fun n y => hle _ _ (hPb n x) (hQb n y) n)]
    simp only [integral_mul_const,integral_const_mul,q]
  simp_rw [hinner]
  rw [integral_bounded_series μ _ _ (fun n => ((hP n).mul_const _).mul_const _) hs
    (fun n x => hle _ _ (hPb n x) (hq n) n)]
  simp only [integral_mul_const,q]

#print axioms integral_bounded_series
#print axioms integrate_independent_series
end Response.SATModel.EnergyBridge

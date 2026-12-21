module

public import Response.SATSign.FiniteResponse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

namespace Response.SATSign
open Finset MeasureTheory

theorem capped_difference_sum (G : ℕ → ℝ) (n N : ℕ) :
    G (min n N) = G 0 + ∑ a ∈ range N, if a<n then G (a+1)-G a else 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    by_cases h : k<n
    · rw [ite_eq_left h, min_eq_right (show k≤n by omega), min_eq_right (show k+1≤n by omega)]
      ring
    · rw [ite_eq_right h, add_zero, min_eq_left (show n≤k by omega), min_eq_left (show n≤k+1 by omega)]

/-- Finite-step upper tail used for a positive Schur row. The omitted
tail is controlled by monotonicity of the *true* sequence g, not by
extending a computed upper-envelope slope to untested indices. -/
theorem capped_tail_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {t : Ω → ℕ} (hm : Measurable t)
    {g G : ℕ → ℝ} {N : ℕ} (hg : Antitone g) (hi : Integrable (fun x => g (t x)) μ)
    (hG : ∀ a ≤ N, g a ≤ G a) :
    (∫ x, g (t x) ∂μ) ≤ G 0 +
      ∑ a ∈ range N, (G (a+1)-G a)*μ.real {x | a<t x} := by
  let h (a : ℕ) (x : Ω) := if a<t x then G (a+1)-G a else 0
  have he (a : ℕ) : MeasurableSet {x | a<t x} := measurableSet_lt measurable_const hm
  have h_eq (a : ℕ) : h a = Set.indicator {x | a<t x} (fun _ => G (a+1)-G a) := by
    funext x
    by_cases hx : a<t x <;> simp [h,Set.indicator, hx]
  have h_int (a : ℕ) : Integrable (h a) μ := by
    rw [h_eq]
    exact (integrable_const _).indicator (he a)
  have h_val (a : ℕ) : ∫ x, h a x ∂μ = (G (a+1)-G a)*μ.real {x | a<t x} := by
    rw [h_eq,integral_indicator (he a),setIntegral_const]
    simp [mul_comm]
  let F := fun x => G 0 + ∑ a ∈ range N,h a x
  have hF : Integrable F μ := (integrable_const _).add
    (integrable_finsetSum (f := h) (range N) (fun a _ => h_int a))
  have h_le : ∫ x,g (t x) ∂μ ≤ ∫ x,F x ∂μ := by
    apply integral_mono hi hF
    intro x
    change g (t x) ≤ G 0 + ∑ a ∈ range N,h a x
    rw [show (G 0 + ∑ a ∈ range N,h a x) = G (min (t x) N) from (capped_difference_sum G (t x) N).symm]
    exact (hg (min_le_left _ _)).trans (hG _ (min_le_right _ _))
  unfold F at h_le
  rwa [integral_add (integrable_const _) (integrable_finsetSum (f := h) (range N) (fun a _ => h_int a)),
    integral_finsetSum _ (fun a _ => h_int a), integral_const,
    probReal_univ, one_smul, show (∑ a ∈ range N,∫ x,h a x ∂μ) =
      ∑ a ∈ range N, (G (a+1)-G a)*μ.real {x | a<t x} from sum_congr rfl (fun a _ => h_val a)]
    at h_le

end Response.SATSign

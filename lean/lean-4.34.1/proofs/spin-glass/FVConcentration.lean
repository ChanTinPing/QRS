module

public import FVTerminalEdge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section

/-! # Direct concentration-function bound for a binary Gibbs response

This recovers the explicit short-length estimate in the first version of
the finite-variance argument. Neither atomlessness nor a moment assumption
is needed for this inequality. The concentration radius is arbitrary.
-/

namespace FVTerminal
open MeasureTheory Real SpinChain
noncomputable section

variable {m : ℝ → ℝ} {θ : ℝ}

private theorem gap_cosh {z : ℝ} (ho : Odds m θ) (hz : m z = 0) (x : ℝ) :
    gap m x = (cosh (θ * (x-z)) ^ 2)⁻¹ := by
  let t := θ * (x-z)
  have h₁ : 1 + m x = exp (2*t) * (1-m x) := by
    simpa only [hz, sub_zero, add_zero, mul_one, mul_assoc, t] using ho z x
  have h₂ : 1 - m x = exp (-(2*t)) * (1+m x) := by
    have h := ho x z
    rw [hz, add_zero, sub_zero, one_mul, one_mul, show 2*θ*(z-x) = -(2*t) by unfold t; ring] at h
    exact h
  have h₃ : cosh t ^ 2 = (exp (2*t) + exp (-(2*t)) + 2) / 4 := by
    have := cosh_two_mul t
    rw [cosh_eq (2*t)] at this
    linarith only [this, cosh_sq_sub_sinh_sq t]
  rw [← one_div, eq_div_iff (by positivity)]
  change (1 - m x ^ 2) * cosh t ^ 2 = 1
  rw [h₃]
  linarith only [congrArg (fun u => u * (1 + m x)) h₁, congrArg (fun u => u * (1 - m x)) h₂]

/-- Infinite biases give zero loss. Otherwise the response has a center. -/
theorem gap_profile (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (ht : 0 < θ) :
    ∃ z : ℝ, ∀ x, gap m x ≤ (cosh (θ * (x-z)) ^ 2)⁻¹ := by
  by_cases h : ∃ x, |m x| < 1
  · obtain ⟨x,hx⟩ := h
    have h₁ : 0 < 1 + m x := by linarith [(abs_lt.mp hx).1]
    have h₂ : 0 < 1 - m x := by linarith [(abs_lt.mp hx).2]
    let z := x + log ((1 - m x) / (1 + m x)) / (2*θ)
    have he : exp (2*θ*(z-x)) = (1 - m x) / (1 + m x) := by
      unfold z
      rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity : 2*θ ≠ 0), exp_log (by positivity)]
    have hz : m z = 0 := by
      have h' := ho x z
      rw [he, mul_comm (1-m z), ← mul_assoc, div_mul_cancel₀ _ h₁.ne'] at h'
      exact (mul_eq_zero.mp (show m z * (1-m x) = 0 by linarith only [h'])).resolve_right h₂.ne'
    exact ⟨z, fun y => (gap_cosh ho hz y).le⟩
  · refine ⟨0, fun x => ?_⟩
    have hx : |m x| = 1 := le_antisymm (hm x) (le_of_not_gt fun h' => h ⟨x,h'⟩)
    rw [gap, ← sq_abs, hx, one_pow, sub_self]
    positivity

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def concentration (r : ℝ) := ⨆ z : ℝ, ν.real {x | |x-z| ≤ r}

/-- Uniform in the bias, including priors supported on just one sign. -/
theorem concentration_bound (hf : Measurable m) (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ)
    (ht : 0 < θ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, (1 - m x ^ 2) ∂ν) ≤ concentration ν r + (cosh (θ * r) ^ 2)⁻¹ := by
  obtain ⟨z,hz⟩ := gap_profile hm ho ht
  let A := {x : ℝ | |x-z| ≤ r}
  have hA : MeasurableSet A := measurableSet_le (show Measurable fun x => |x-z| by fun_prop) measurable_const
  have hi : Integrable (gap m) ν := int_bound (by unfold gap; fun_prop) 1 fun x => by
    rw [abs_of_nonneg (gap_range hm x).1]
    exact (gap_range hm x).2
  have ha : ν.real A ≤ concentration ν r := by
    have hb : BddAbove (Set.range (fun t : ℝ => ν.real {x | |x-t| ≤ r})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t,rfl⟩
      exact measureReal_le_one
    exact le_ciSup hb z
  let c := (cosh (θ * r) ^ 2)⁻¹
  have h (x) : gap m x ≤ A.indicator (fun _ => (1:ℝ)) x + c := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact (gap_range hm x).2.trans (le_add_of_nonneg_right (by unfold c; positivity))
    · rw [Set.indicator_of_notMem hx, zero_add]
      have hlt : r < |x-z| := lt_of_not_ge hx
      have he : cosh (θ*r) ≤ cosh (θ*(x-z)) := by
        rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg ht.le hr), abs_mul, abs_of_pos ht]
        exact mul_le_mul_of_nonneg_left hlt.le ht.le
      exact (hz x).trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_left₀ (cosh_pos _).le he _))
  have hI := (integrable_const (μ := ν) (1:ℝ)).indicator hA
  have h' := integral_mono hi (hI.add (integrable_const c)) h
  simp only [Pi.add_apply, integral_add hI (integrable_const c), integral_indicator hA] at h'
  rw [setIntegral_const, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at h'
  exact h'.trans (add_le_add_left ha _)

theorem concentration_sqrt (hf : Measurable m) (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ)
    (ht : 0 < θ) :
    (∫ x, (1 - m x ^ 2) ∂ν) ≤ concentration ν (√θ)⁻¹ + (cosh (√θ) ^ 2)⁻¹ := by
  have h : θ * (√θ)⁻¹ = √θ := by
    rw [← div_eq_mul_inv, div_eq_iff (by positivity), mul_self_sqrt ht.le]
  simpa only [h] using concentration_bound ν hf hm ho ht (inv_nonneg.mpr (sqrt_nonneg θ))

/-- The same bound under the full independent disorder measure. -/
theorem edge_concentration {L : ℕ} {p : Spin L → ℝ} {β σ : ℝ} {per : Bool}
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    {e : Edge L} (he : e.1 < e.2) (ht : 0 < amplitude per β σ e)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ g, loss per β σ p e g ∂iid ν (Edge L)) ≤
      concentration ν r + (cosh (amplitude per β σ e * r) ^ 2)⁻¹ := by
  apply withEdge_le e (loss_int hp hn e)
  intro g
  exact concentration_bound ν (m := fun u => corr per β σ p e (Function.update g e u))
    ((measurable_corr _ _ _ _ _).comp (measurable_update g)) (fun _ => corr_le hp hn _ _)
    (edge_odds hp hn per β σ g e he) ht hr

end
end FVTerminal

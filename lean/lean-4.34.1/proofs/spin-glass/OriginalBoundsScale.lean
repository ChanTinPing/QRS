module

public import FVConditional
public import FVFlexible
@[expose] public section

/-! # Parameters and constants of the original large-scale estimate -/

namespace OriginalBounds
open MeasureTheory Real Scales ChainOrder FVConditional FVFlexible Filter
noncomputable section

def cutoff (β σ ε : ℝ) := (β * (√β)^(1-ε))^(1/σ)

def decay (σ ε h : ℝ) :=
  min (1/2:ℝ) (min (1-3*ε-3*σ*h) (min h ((1-ε)/σ - 1)))

def coeff (p c : ℝ) := 2 * (p⁻¹ + (4*c+32))

def logCoeff (C c ε η : ℝ) := √C * √(2 * (25 / √(ε/2) + (4*c+32)/η))

variable {σ ε h β x τ p c η : ℝ}

theorem decay_pos (hs : 0 < σ) (hu : ε < 1-σ) (hh : 0 < h)
    (hh' : h < (1-3*ε)/(3*σ)) : 0 < decay σ ε h := by
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 3*σ)).mp hh'
  have h₂ : 1 < (1-ε)/σ := (one_lt_div hs).mpr (by linarith)
  exact lt_min (by norm_num) (lt_min (by linarith) (lt_min hh (by linarith)))

theorem above_cutoff (hs : 0 < σ) (he : ε < 1) (hb : 0 < β)
    {N : ℝ} (ht : cutoff β σ ε < N) :
    √β < target N β σ ε := by
  have h := rpow_lt_rpow (by unfold cutoff; positivity) ht hs
  rw [cutoff, ← rpow_mul (by positivity), one_div, inv_mul_cancel₀ hs.ne', rpow_one] at h
  have h₁ : (√β)^(1-ε) < N^σ / β := (lt_div_iff₀ hb).mpr (by linarith only [h])
  have hu : 0 < 1-ε := by linarith
  have h₂ := rpow_lt_rpow (by positivity) h₁ (by positivity : 0 < 1/(1-ε))
  rw [target,one_div]
  rwa [← rpow_mul (by positivity), one_div, mul_inv_cancel₀ hu.ne', rpow_one] at h₂

theorem log_threshold (hε : 0 < ε) (p τ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∀ x : ℝ, √β ≤ x →
      1 ≤ log x ∧ 32 ≤ ε/2 * log x ∧ -log (τ/4) ≤ ε/2 * log x ∧
        -log (√p * τ/4) ≤ ε/2 * log x := by
  let a := max 1 (max (32 / (ε/2)) (max (-log (τ/4)/(ε/2)) (-log (√p*τ/4)/(ε/2))))
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_sqrt_atTop).eventually (eventually_ge_atTop a))
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro β hb x hx
  have hβ : 0 < β := zero_lt_one.trans_le ((le_max_left _ _).trans hb)
  have h : a ≤ log x := (hB β ((le_max_right _ _).trans hb)).trans
    (log_le_log (by positivity) hx)
  simp only [a, max_le_iff, div_le_iff₀ (by positivity : 0 < ε/2)] at h
  rw [mul_comm (ε/2)]
  exact h

theorem coeff_pos (hp : 0 < p) (hc : 0 < c) : 0 < coeff p c := by
  unfold coeff
  positivity

/-- After collapsing the powers, change the Gaussian strength back to τ. -/
theorem strength_bound (hp : 0 < p) (hu : p ≤ 1) (hc : 0 < c)
    (ht : 0 < τ) (hx : 0 < x) (ε η : ℝ) :
    √(2 * (D (√p * τ * x^ε / 4) + (4*c+32) * x^(-η))) ≤
      √(coeff p c * D (τ * x^ε / 4) + coeff p c * x^(-η)) := by
  let y := τ * x^ε / 4
  have hd : D (√p * τ * x^ε / 4) ≤ p⁻¹ * D y := by
    rw [show √p * τ * x^ε / 4 = √p * y by unfold y; ring]
    exact (le_inv_mul_iff₀ hp).mpr (dilation hp hu (by unfold y; positivity))
  apply sqrt_le_sqrt
  unfold coeff
  have h₁ := mul_nonneg (show 0 ≤ 4*c+32 by positivity) (D_nonneg y)
  have h₂ := mul_nonneg (inv_nonneg.mpr hp.le) (show 0 ≤ x^(-η) by positivity)
  unfold y at *
  linarith only [hd,h₁,h₂]

theorem log_bound {C : ℝ} (hC : 0 < C) (hc : 0 < c) (hx : 0 < x)
    (hl : 1 ≤ log x)
    (hd : √(2 * (D (τ * x^ε / 4) + (4*c+32) * x^(-η))) ≤
      √(2 * (25 / √(ε/2) + (4*c+32)/η)) / √(√(log x))) :
    √(C * D (τ * x^ε / 4) + C * x^(-η)) ≤ logCoeff C c ε η * (log x)^(-(1/4:ℝ)) := by
  have hy : 0 ≤ log x := zero_le_one.trans hl
  have he : (log x)^(-(1/4:ℝ)) = (√(√(log x)))⁻¹ := by
    rw [rpow_neg hy, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hy]
    norm_num
  rw [logCoeff, he, mul_assoc, ← div_eq_mul_inv, ← mul_add, sqrt_mul hC.le]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  refine le_trans (sqrt_le_sqrt ?_) hd
  have hp := mul_nonneg hc.le (show 0 ≤ x^(-η) by positivity)
  linarith [D_nonneg (τ * x^ε / 4), show 0 ≤ x^(-η) by positivity]

end
end OriginalBounds

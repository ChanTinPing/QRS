module

public import FVInduction
@[expose] public section

/-!
# Uniform rates across the stopping scale

Use log β divided by twelve as the smallest log size for the induction.
Smaller volumes satisfy the direct estimate with both terms of the same
order. No separate power of β is needed in the final error.
-/

namespace FVRate
open FVStep FVScale ChainOrder MeasureTheory Filter Real
noncomputable section

variable {σ τ C A t y : ℝ}

def coeff (σ C A : ℝ) := 2 * (12*A + reserve σ C 1)

theorem coeff_le (hs : 1/2 < σ) (hu : σ < 1) (ha : 0 < A) (C : ℝ) :
    2*A ≤ coeff σ C A := by
  unfold coeff
  linarith [reserve_nn hs hu C 1]

private theorem exponential (ht : 1 ≤ t) :
    exp (-t/2) + exp (-t/6) ≤ 12/√(√t) := by
  have hp : 0 < t := by linarith
  have hh : √t ≤ t := by rw [sqrt_le_iff]; constructor <;> nlinarith
  have hh' : √(√t) ≤ t := (sqrt_le_sqrt hh).trans hh
  have he : exp (-t/6) ≤ 6/t := by
    rw [neg_div, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) hp]
    linarith [add_one_le_exp (t/6)]
  have ha : exp (-t/2) ≤ exp (-t/6) := exp_le_exp.mpr (by linarith)
  refine (show exp (-t/2) + exp (-t/6) ≤ 12/t by
    rw [show (12:ℝ)/t = 6/t + 6/t by ring]; exact add_le_add (ha.trans he) he).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hh'

theorem cost (hs : 1/2 < σ) (hu : σ < 1) (ha : 0 < A) (C : ℝ) (ht : 1 ≤ t)
    (hy : 0 < y) (hy' : y ≤ 12*t) :
    A * (exp (-t/2) + exp (-t/6)) + reserve σ C t ≤
      coeff σ C A * y^(-(1/4:ℝ)) := by
  have hp : 0 < t := by linarith
  have hr : reserve σ C t = reserve σ C 1 / √(√t) := by simp [reserve]
  have he : y^(-(1/4:ℝ)) = (√(√y))⁻¹ := by
    rw [rpow_neg hy.le, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hy.le]
    norm_num
  have hh : √(√y) ≤ 2*√(√t) := by
    refine (sqrt_le_sqrt (sqrt_le_sqrt (show y ≤ 16*t by linarith))).trans_eq ?_
    rw [sqrt_mul (by norm_num), sqrt_mul (sqrt_nonneg _)]
    rw [show √(√(16:ℝ)) = 2 by
      rw [show (16:ℝ) = 4^2 by norm_num, sqrt_sq (by norm_num),
        show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]]
  rw [hr, he, coeff, ← div_eq_mul_inv]
  refine (add_le_add (mul_le_mul_of_nonneg_left (exponential ht) ha.le) le_rfl).trans ?_
  rw [← mul_div_assoc, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := reserve_nn hs hu C 1
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem small {β : ℝ} {L : ℕ} (hu : σ < 1) (hb : 0 < β) (hL : 0 < L)
    (hl : log L < log β/12) :
    β⁻¹ * (L:ℝ)^(σ-1/2) ≤ (L:ℝ)^(-(1/2:ℝ)) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have ht := log_nonneg (by exact_mod_cast hL : (1:ℝ) ≤ L)
  rw [rpow_def_of_pos hp, rpow_def_of_pos hp,
    show β⁻¹ = exp (-log β) by rw [exp_neg, exp_log hb], ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hu.le ht]

theorem joint_scale (hs : 1/2 < σ) (hu : σ < 1)
    (hτ : 0 < τ) (hC : 0 < C) (ha : 0 < A) :
    ∃ B : ℝ, 1 < B ∧ ∀ β ≥ B, ∀ L : ℕ, 0 < L →
      ∀ {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
        (ν : Measure S) [IsProbabilityMeasure ν] (Y : S → ℕ → ℝ),
        (∀ ω i, i < L → |Y ω i| = 1) → Pairs ν Y β σ τ C L → Ends ν Y β σ A L →
        deficit ν Y 0 L ≤ coeff σ C A *
          ((L:ℝ)^(-(1/2:ℝ)) + (log β)^(-(1/4:ℝ))) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ready_eventually hu τ)
  let R := max 1 T
  have hp : 1 ≤ R := le_max_left _ _
  refine ⟨exp (12*R), one_lt_exp_iff.mpr (by linarith), ?_⟩
  intro β hb L hL S _ _ _ ν _ Y hx hpair hend
  have hb₀ := (exp_pos _).trans_le hb
  have hlog := (le_log_iff_exp_le hb₀).mpr hb
  have hy : 0 < log β := by linarith
  have hk := coeff_le hs hu ha C
  have hpos : 0 < coeff σ C A := by linarith
  rcases lt_or_ge (log L) (log β / 12) with hl | hl
  · have h := hend hL (Nat.zero_add L).le
    have hu' := small hu hb₀ hL hl
    exact h.trans ((show A * (_ + _) ≤ 2*A * (L:ℝ)^(-(1/2:ℝ)) from
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu') ha.le).trans_eq (by ring)).trans
        (mul_le_mul hk (le_add_of_nonneg_right (by positivity)) (by positivity) hpos.le))
  · refine (le_add_of_nonneg_right (reserve_nn hs hu C (log L))).trans ?_
    refine sum_scales hpair hend hx hs hu hτ hC ha ((one_lt_exp_iff.mpr (by linarith : 0 < 12*R)).le.trans hb)
      (by linarith : 12 * (log β / 12) ≤ log β) ?_ hL (Nat.zero_add L).le hl
    · intro t ht
      have hh : R ≤ t := by linarith
      refine ⟨hT t ((le_max_right _ _).trans hh), ?_⟩
      exact (cost hs hu ha C (hp.trans hh) hy (by linarith)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hpos.le)

end
end FVRate

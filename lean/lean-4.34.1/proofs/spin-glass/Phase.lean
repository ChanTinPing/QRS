module

public import Order
public import WeakUniqueness
public import ChainHigh
@[expose] public section

/-!
# The two tests of low-temperature order

The quantifier order is common to both conclusions. First choose the
exponent, then one threshold. Every fixed inverse temperature above that
threshold has both properties. The intervals can depend on the exponent
and the temperature. They are chosen before the disorder sample.
-/

namespace SpinChain
open MeasureTheory Filter
noncomputable section

def meanSquare (periodic : Bool) (β σ : ℝ) (L : ℕ) : ℝ :=
  expect periodic β σ (fun _ : Spin L => 1) (fun z => overlap z ^ 2)

variable {σ : ℝ}

/-- Positive overlap on the full sequence at fixed positive temperature,
and failure of convergence of the local boundary difference to zero on
a deterministic interval exhaustion of the integer line. -/
theorem low_temperature (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β > B,
      (∀ periodic, ∀ L > 0, 1/2 < meanSquare periodic β σ L ∧ meanSquare periodic β σ L ≤ 1) ∧
      (∀ periodic, 1/2 ≤ liminf (meanSquare periodic β σ) atTop) ∧
      WeakUniqueness.Separation InfiniteExterior.μ InfiniteExterior.project β σ := by
  obtain ⟨A, hA⟩ := order_all (by linarith : 0 ≤ σ) hu (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨D, hD⟩ := WeakUniqueness.gap LocalField.positive hσ hu
  refine ⟨max 1 (max A D), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro β hb
  have hab := (max_lt_iff.mp (max_lt_iff.mp hb).2)
  have ho (periodic : Bool) (L : ℕ) (hl : 0 < L) :
      1/2 < meanSquare periodic β σ L ∧ meanSquare periodic β σ L ≤ 1 := by
    have hp : ∑ _ : Spin L, (1 : ℝ) ≠ 0 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
      exact_mod_cast (Fintype.card_pos (α := Spin L)).ne'
    have h := (hA β hab.1.le L hl periodic (fun _ => 1) (fun _ => zero_le_one) hp).2.2
    rw [show (1 : ℝ)-1/2 = 1/2 by norm_num] at h
    exact h
  refine ⟨ho, ?_, hD β hab.2.le⟩
  intro periodic
  have hm : IsBoundedUnder (· ≤ ·) atTop (meanSquare periodic β σ) :=
    ⟨1, eventually_map.mpr ((eventually_gt_atTop 0).mono fun L hL => (ho periodic L hL).2)⟩
  exact le_liminf_of_le hm.isCoboundedUnder_ge
    ((eventually_gt_atTop 0).mono fun L hL => (ho periodic L hL).1.le)

/-- A high-temperature interval and a low-temperature half-line for the
same observable and the same coupling law, with the boundary test in
the low-temperature regime. No monotonicity in temperature is assumed. -/
theorem two_regimes (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ b B : ℝ, 0 < b ∧ b < B ∧
      (∀ β : ℝ, |β| ≤ b → ∀ periodic, Tendsto (meanSquare periodic β σ) atTop (nhds 0)) ∧
      (∀ β > B, (∀ periodic, 1/2 ≤ liminf (meanSquare periodic β σ) atTop) ∧
        WeakUniqueness.Separation InfiniteExterior.μ InfiniteExterior.project β σ) := by
  obtain ⟨b, hb, ht⟩ := overlap_vanishes hσ
  obtain ⟨A, _, ho⟩ := low_temperature hσ hu
  exact ⟨b, max (b + 1) A, hb, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    fun β h p => ht (fun _ => β) (fun _ => p) (fun _ => h),
    fun β h => (ho β (max_lt_iff.mp h).2).2⟩

end
end SpinChain

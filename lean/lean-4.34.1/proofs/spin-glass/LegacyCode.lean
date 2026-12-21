module

public import LegacyCodeEnergy
public import LegacyCodeVariance
@[expose] public section

/-! # Both forms of the fixed-temperature prior obstruction

At every L ≥ 128 choose the very same M = floor(exp(L/100)) words
for the two metrics, every exponent and all inverse temperatures.
The plain uniform code is the case rev = false. Setting rev = true
adds the reversal of each word. The original overlap and path tests
remain valid on representatives. The Gaussian maximum estimate uses
the independent planted bonds instead of interpolation.
-/

namespace LegacyCode
open SpinChain PriorCode Real MeasureTheory FiniteField
noncomputable section

variable {L : ℕ} {σ β : ℝ}

namespace Design

variable (D : Design L)

theorem linear_maximum (per : Bool) (σ : ℝ) :
    gain * L / 256 ≤ ∫ g, D.maximum per σ g ∂std (Edge L) := by
  have h : (L:ℝ) ≤ 256*(L/128:ℕ) :=
    by exact_mod_cast (show L ≤ 256*(L/128) by have := D.large; omega)
  refine le_trans ?_ (D.maximum_lower per σ)
  linarith [mul_le_mul_of_nonneg_right h gain_pos.le]

theorem linear_energy (hb : 512 / gain ≤ β) (rev per : Bool) (σ : ℝ) :
    gain * L / 512 ≤ ∫ g, thermal per β σ (D.weight rev) g ∂std (Edge L) := by
  have hp := gain_pos
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hn : 0 < (count L:ℝ) := by
    exact_mod_cast (show 0 < count L from Nat.zero_lt_of_lt (D.pick (fun _ => false)).isLt)
  have hM : log (count L) ≤ (L:ℝ)/100 :=
    (log_le_iff_le_exp hn).mpr (Nat.floor_le (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left (D.linear_maximum per σ) hβ.le
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hb) (Nat.cast_nonneg (α := ℝ) L)
  apply le_of_mul_le_mul_left _ hβ
  linarith [D.thermal_lower rev β σ per]

theorem obstruction (hs : 1/2 < σ) (hb : 512 / gain ≤ β) (rev per : Bool) :
    gain / (1024 * scale σ * β) ≤ SpinChain.expect per β σ (D.weight rev) small := by
  have hp := gain_pos
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hk := scale_pos σ
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by have := D.large; omega)
  have hu := energy_upper (per := per) (σ := σ) (D.nonneg rev) (D.total rev) (D.good rev) hβ
  have hv := PriorCode.variance per hs L
  have hx : 0 ≤ SpinChain.expect per β σ (D.weight rev) small := by
    rw [SpinChain.expect_energy]
    refine integral_nonneg fun g => Finset.sum_nonneg fun w _ => ?_
    have h : ∀ x, 0 ≤ Covariance.law (D.weight rev) (energy per σ g) β x :=
      FVTerminal.gibbs_nonneg (D.nonneg rev) g
    exact mul_nonneg (Covariance.base_nonneg h h w) (by unfold small; split <;> norm_num)
  have h₃ := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * β)) hx)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ h₀
  linarith [D.linear_energy hb rev per σ]

end Design

/-- All code and probability conclusions with a common sequence of deterministic choices. -/
theorem appendix :
    ∃ P : ∀ L, 128 ≤ L → Design L,
      ∀ L (hL : 128 ≤ L), let D := P L hL
      (Function.Injective D.word ∧
        (D.support false).card = ⌊exp (L/100)⌋₊ ∧
        (D.support true).card = 2*⌊exp (L/100)⌋₊ ∧
        (∀ i, D.weight false (ChainBoundary.flip L (D.word i)) = 0) ∧
        (∀ x, D.weight true (ChainBoundary.flip L x) = D.weight true x)) ∧
      (∀ i j, i ≠ j →
        |overlap (D.word i,D.word j)| < 1/2 ∧
        L-1 ≤ 4 * (different (D.word i) (D.word j)).card ∧
        ∀ per σ, (L:ℝ)-1 ≤ ∫ g,
          (energy per σ g (D.word i) - energy per σ g (D.word j))^2 ∂std (Edge L)) ∧
      ∀ per σ, gain * L / 256 ≤ (∫ g, D.maximum per σ g ∂std (Edge L)) ∧
        ∀ β ≥ 512 / gain, ∀ rev,
          gain * L / 512 ≤ (∫ g, thermal per β σ (D.weight rev) g ∂std (Edge L)) ∧
          (1/2 < σ → gain / (1024 * scale σ * β) ≤
            SpinChain.expect per β σ (D.weight rev)
              (fun w => if |overlap w| < 1/2 then 1 else 0)) := by
  refine ⟨fun _ hL => Classical.choice (design hL),?_⟩
  intro L hL D
  refine ⟨⟨D.word_inj,?_,?_,D.plain,D.reversed⟩,
    fun _ _ h => ⟨D.overlap_lt h,D.path_count h,D.energy_distance h⟩,
    fun per σ => ⟨D.linear_maximum per σ,
      fun _ hb rev => ⟨D.linear_energy hb rev per σ,fun hs => D.obstruction hs hb rev per⟩⟩⟩
  · simpa only [Bool.false_eq_true,ite_false,one_mul,count] using D.card false
  · exact D.card true

end
end LegacyCode

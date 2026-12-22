module

public import PriorCodeLower
public import Mathlib.Analysis.PSeries
@[expose] public section

/-!
# Appendix B: small overlaps at fixed temperature

One sequence of deterministic zero-one priors, invariant under reversal,
works for both metrics and all exponents above one half. Its construction
is independent of the temperature. The inverse temperature threshold
also works uniformly in the exponent.
-/

namespace PriorCode
open MeasureTheory SpinChain Real FiniteField
noncomputable section
variable {L : ℕ}

def square (σ : ℝ) (n : ℕ) := ((n:ℝ)^(-σ))^2

/-- The scale uses an explicit natural cast for a stable exported definition. -/
def scale (σ : ℝ) := ((2 : ℕ) : ℝ) * (1 + ∑' n, square σ n)

theorem scale_pos (σ : ℝ) : 0 < scale σ := by
  have h : 0 ≤ ∑' n, square σ n := tsum_nonneg fun _ => sq_nonneg _
  unfold scale
  positivity

private theorem subsum {σ : ℝ} (hσ : 1/2 < σ)
    {S : Finset (Fin L)} {f : Fin L → ℕ} (hi : Set.InjOn f S) :
    ∑ j ∈ S, square σ (f j) ≤ ∑' n, square σ n := by
  have h : Summable (square σ) := by
    have he : square σ = fun n : ℕ => (n:ℝ)^(-σ * 2) := by
      funext n
      rw [square,← rpow_mul_natCast (by positivity),Nat.cast_ofNat]
    rw [he,summable_nat_rpow]
    linarith
  rw [← Finset.sum_image hi]
  exact h.sum_le_tsum _ fun _ _ => sq_nonneg _

theorem variance (per : Bool) {σ : ℝ} (hσ : 1/2 < σ) (L : ℕ) :
    ∑ e : Edge L, alpha per σ e ^ 2 ≤ L * scale σ := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin L) : ∑ j : Fin L, alpha per σ (i,j)^2 ≤ scale σ := by
    let S := Finset.univ.filter (fun j : Fin L => i < j)
    let d := fun j : Fin L => j.val - i.val
    have hi : Set.InjOn d S := by
      intro x hx y hy he
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      unfold d at he
      omega
    have hi' : Set.InjOn (fun j => L - d j) S := by
      intro x hx y hy he
      apply hi hx hy
      change L - d x = L - d y at he
      unfold d at *
      omega
    have he : (∑ j : Fin L, alpha per σ (i,j)^2) =
        ∑ j ∈ S, square σ (SpinChain.dist per (i,j)) := by
      unfold S
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [alpha,amplitude,square,ite_pow]
    rw [he]
    refine le_trans (Finset.sum_le_sum (g := fun j => square σ (d j) + square σ (L-d j))
      (fun j _ => ?_)) ?_
    · have hh : SpinChain.dist per (i,j) = d j ∨ SpinChain.dist per (i,j) = L-d j := by
        simp only [SpinChain.dist,d]
        split <;> omega
      rcases hh with h|h <;> rw [h]
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [Finset.sum_add_distrib]
      simp only [scale, Nat.cast_ofNat]
      linarith [subsum hσ hi,subsum hσ hi']
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

private theorem positive_probability (per : Bool) (σ β : ℝ)
    (c : Spin (L/128) → Spin L) :
    0 ≤ SpinChain.expect per β σ (prior c) small := by
  rw [SpinChain.expect_energy]
  refine integral_nonneg fun g => Finset.sum_nonneg fun w _ => ?_
  have h : ∀ x, 0 ≤ Covariance.law (prior c) (energy per σ g) β x :=
    FVTerminal.gibbs_nonneg (prior_nonneg c) g
  exact mul_nonneg (Covariance.base_nonneg h h w) (by unfold small; split <;> norm_num)

theorem obstruction {σ β : ℝ} (hs : 1/2 < σ) (hb : 512 / gain ≤ β)
    (hL : 128 ≤ L) (c : Spin (L/128) → Spin L)
    (hc : ∀ i j, i ≠ j → |raw (c i) (c j)| < (L:ℝ)/4) (per : Bool) :
    (gain / (1024 * scale σ)) / β ≤ SpinChain.expect per β σ (prior c) small := by
  let m := L/128
  have h₁ : 128*m ≤ L := by unfold m; omega
  have h₂ : (L:ℝ) ≤ 256*m := by
    exact_mod_cast (show L ≤ 256*m by unfold m; omega)
  have hp := gain_pos
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hk := scale_pos σ
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hh := lower (by omega : 2*m ≤ L) c β σ per
  have hu := energy_upper (per := per) (σ := σ) (prior_nonneg c)
    (prior_total c) (prior_good hL h₁ hc) hβ
  have hv := variance per hs L
  have h₃ := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * β)) (positive_probability per σ β c))
  have h₄ := hh.trans (mul_le_mul_of_nonneg_left h₃ hβ.le)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hβ.le hp.le)
  have h₆ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hb) h₀.le
  rw [div_le_iff₀ hβ,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos h₀ hβ)
  linarith

/-- The same deterministic prior at length L works for all strengths
above threshold and both distance conventions. -/
theorem appendix :
    ∃ P : ∀ L, Spin L → ℝ,
      (∀ L, (∀ x, P L x = 0 ∨ P L x = 1) ∧ (∑ x, P L x ≠ 0) ∧
        ∀ x, P L (ChainBoundary.flip L x) = P L x) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ σ : ℝ, 1/2 < σ → ∃ c : ℝ, 0 < c ∧
        ∀ β ≥ B, ∀ L ≥ 128, ∀ per : Bool,
          c / β ≤ SpinChain.expect per β σ (P L)
            (fun w => if |overlap w| < 1/2 then 1 else 0) := by
  have hh (L : ℕ) : ∃ c : Spin (L/128) → Spin L, 128 ≤ L →
      ∀ i j, i ≠ j → |raw (c i) (c j)| < (L:ℝ)/4 := by
    by_cases hl : 128 ≤ L
    · obtain ⟨c,hc⟩ := code hl (show 128 * (L/128) ≤ L by omega)
      exact ⟨c,fun _ => hc⟩
    · exact ⟨fun _ _ => false,fun h => (hl h).elim⟩
  choose c hc using hh
  have hp := gain_pos
  refine ⟨fun L => prior (c L),fun L => ⟨prior_range _,prior_total _,prior_symm _⟩,
    512/gain,by positivity,?_⟩
  intro σ hσ
  have hs := scale_pos σ
  exact ⟨gain/(1024*scale σ), by positivity,
    fun _ hb L hL => obstruction hσ hb hL (c L) (hc L hL)⟩

end
end PriorCode

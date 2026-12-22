module

public import TrueFourCycleIndependentOffShortActualHarmonicGrid
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Positive powers absorb the actual accepted logarithmic grid. -/
theorem off_short_log_mulgap_small (γ : ℝ) (hγ : 0<γ) :
    Tendsto (fun n : ℕ=>Real.log (n:ℝ)*(n:ℝ)^(-γ)) atTop (𝓝 0) := by
  let u := γ/2
  have hu : 0<u := by dsimp [u]; linarith
  have hTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ=>u⁻¹*(n:ℝ)^(-u)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop hu).comp hTop
    simpa [Function.comp_def] using ht.const_mul u⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    exact mul_nonneg (Real.log_nonneg hn') (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hp : (0:ℝ)<n := by linarith
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp u)
    rw [Real.log_rpow hp] at h
    have hL : Real.log (n:ℝ)≤u⁻¹*(n:ℝ)^u := by
      apply (mul_le_mul_iff_right₀ hu).mp
      rw [←mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]
      linarith
    calc
      _ ≤ (u⁻¹*(n:ℝ)^u)*(n:ℝ)^(-γ) :=
        mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hp.le _)
      _ = _ := by
        rw [mul_assoc,←Real.rpow_add hp]
        congr 2
        dsimp [u]
        ring

theorem off_short_true_reciprocal_weighted_budget_small
    (H : ℕ→ℕ) (m₀ : ℕ→ℝ) (cost : ℕ→ℕ→ℝ) (γ C : ℝ)
    (hγ : 0<γ) (hC : 0≤C)
    (hGrid : ∀ᶠ N : ℕ in atTop,
      1≤ m₀ N-3*(H N:ℝ) ∧ m₀ N≤(N:ℝ)^2)
    (hPrice : ∀ᶠ N : ℕ in atTop,∀ i∈range (H N),
      0≤cost N i ∧
      cost N i/(N:ℝ)^(3/2:ℝ)≤(3/(m₀ N-3*(i:ℝ)))*(C*(N:ℝ)^(-γ))) :
    Tendsto (fun N=>(∑ i∈range (H N),cost N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  have ht := (off_short_log_mulgap_small γ hγ).const_mul (2*C)
  simp only [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hPrice] with N hn
    exact div_nonneg (Finset.sum_nonneg fun i hi=>(hn i hi).1) (by positivity)
  · filter_upwards [hGrid,hPrice,eventually_ge_atTop (1:ℕ)] with N hg hn hN
    have h₀ : 0< m₀ N := by linarith [Nat.cast_nonneg (α:=ℝ) (H N)]
    have hN' : (1:ℝ)≤N := by exact_mod_cast hN
    have hL : Real.log (m₀ N)-Real.log (m₀ N-3*(H N:ℝ))≤2*Real.log (N:ℝ) := by
      have hI := Real.log_le_log h₀ hg.2
      rw [Real.log_pow] at hI
      have hEnd := Real.log_nonneg hg.1
      norm_num at hI
      linarith
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ i∈range (H N),(3/(m₀ N-3*(i:ℝ)))*(C*(N:ℝ)^(-γ)) :=
        Finset.sum_le_sum fun i hi=>(hn i hi).2
      _ = (∑ i∈range (H N),3/(m₀ N-3*(i:ℝ)))*(C*(N:ℝ)^(-γ)) := (Finset.sum_mul ..).symm
      _ ≤ (2*Real.log (N:ℝ))*(C*(N:ℝ)^(-γ)) :=
        mul_le_mul_of_nonneg_right
          ((off_short_actual_harmonic_mass_grid (m₀ N) (H N) (by linarith [hg.1])).trans hL)
          (by positivity)
      _ = _ := by ring

end
end JSP960.TrueFourCycle

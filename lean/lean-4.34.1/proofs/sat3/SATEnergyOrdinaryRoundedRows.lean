module

public import SATEnergyTypedInventoryRounding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Pay all added singleton words in a single bounded rounding bill. This one
inequality applies to every coarser signed-census cell, even after isolate
deletion. A fixed-cutoff arithmetic constant vanishes after dividing by N. -/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {W K : Type} [Fintype W]

def coarseRowCount (C : W → K) (c : W → ℕ) (k : K) : ℕ :=
  ∑ w ∈ univ.filter (fun w => C w = k), c w

def coarseRowMass (C : W → K) (v : W → ℝ) (k : K) : ℝ :=
  ∑ w ∈ univ.filter (fun w => C w = k), v w

theorem coarse_rounded_row_upper (C : W → K) (ν : W → ℝ) (actual extra : W → ℕ)
    (N B : ℕ) (hν : ∀ w, 0 ≤ ν w) (hcap : ∀ w, actual w ≤ typedFloor N ν w + extra w)
    (hB : ∑ w, extra w ≤ B) (k : K) :
    (coarseRowCount C actual k : ℝ) ≤ (N : ℝ) * coarseRowMass C ν k + B := by
  unfold coarseRowCount coarseRowMass
  rw [Nat.cast_sum, Finset.mul_sum]
  let S := univ.filter (fun w => C w = k)
  change (∑ w ∈ S, (actual w : ℝ)) ≤ (∑ w ∈ S, (N : ℝ) * ν w) + B
  have hpoint (w : W) : (actual w : ℝ) ≤ (N : ℝ) * ν w + extra w := by
    have h₁ : (actual w : ℝ) ≤ (typedFloor N ν w : ℝ) + extra w := by
      exact_mod_cast hcap w
    have h₂ : (typedFloor N ν w : ℝ) ≤ (N : ℝ) * ν w :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hν w))
    exact h₁.trans (add_le_add_left h₂ _)
  have hE : (∑ w ∈ S, extra w) ≤ B :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun w _ _ => Nat.zero_le (extra w))).trans hB
  calc
    _ ≤ ∑ w ∈ S, ((N : ℝ) * ν w + extra w) :=
      sum_le_sum (fun w _ => hpoint w)
    _ ≤ _ := by
      rw [sum_add_distrib, ← Nat.cast_sum]
      have hE' : (↑(∑ w ∈ S, extra w) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hE
      exact add_le_add_right hE' _


/-- Normalizing by the fitted population instead of the nominal scale adds an
explicit rounding error. No assumption that the limiting cut mass is one. -/
theorem coarse_rounded_row_normalized (C : W → K)
    (ν : W → ℝ) (actual extra : W → ℕ) (N B n : ℕ) (hn : 0 < n)
    (hν : ∀ w, 0 ≤ ν w) (hcap : ∀ w, actual w ≤ typedFloor N ν w + extra w)
    (hB : ∑ w, extra w ≤ B) (k : K) :
    (coarseRowCount C actual k : ℝ) / n ≤ coarseRowMass C ν k +
      (|(N : ℝ) / n - 1| * coarseRowMass C ν k + (B : ℝ) / n) := by
  have hνk : 0 ≤ coarseRowMass C ν k := by
    unfold coarseRowMass
    exact Finset.sum_nonneg (fun w _ => hν w)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ((N : ℝ) * coarseRowMass C ν k + B) / n :=
      div_le_div_of_nonneg_right (coarse_rounded_row_upper C ν actual extra N B hν hcap hB k) hn'.le
    _ = coarseRowMass C ν k +
        (((N : ℝ) / n - 1) * coarseRowMass C ν k + (B : ℝ) / n) := by ring
    _ ≤ _ := by
      gcongr
      exact le_abs_self _

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.coarse_rounded_row_upper

#print axioms Response.SATModel.CensusReturn.coarse_rounded_row_normalized

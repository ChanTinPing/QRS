module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Positive finite negative-binomial truncation

A finite telescoping proof, so the reverse-report Jensen estimate can
avoid importing a convergence theorem for the analytic lower series.
This proves the pointwise truncation, not the actual tree derivative
bound.
-/
noncomputable section
open scoped BigOperators
open Finset
namespace Response.SATModel.EnergyBridge

def negBinPrefix (n m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m+1),((n+k).choose k : ℝ)*z^k

theorem negBinPrefix_zero_mul (m : ℕ) (z : ℝ) :
    negBinPrefix 0 m z*(1-z)=1-z^(m+1) := by
  induction m with
  | zero => simp [negBinPrefix]
  | succ m ih =>
    rw [show negBinPrefix 0 (m+1) z = negBinPrefix 0 m z+z^(m+1) by
      unfold negBinPrefix
      rw [Finset.sum_range_succ]
      simp]
    rw [add_mul,ih,pow_succ z (m+1)]
    ring

theorem negBinPrefix_succ_mul (n m : ℕ) (z : ℝ) :
    negBinPrefix (n+1) m z*(1-z) =
      negBinPrefix n m z - ((n+1+m).choose m : ℝ)*z^(m+1) := by
  induction m with
  | zero => simp [negBinPrefix]
  | succ m ih =>
    have hPas : (((n+1+(m+1)).choose (m+1) : ℕ) : ℝ) =
        ((n+1+m).choose m : ℝ)+((n+(m+1)).choose (m+1) : ℝ) := by
      have hL : n+1+(m+1) = (n+1+m).succ := by omega
      have hR : n+(m+1) = n+1+m := by omega
      rw [hL,hR]
      exact_mod_cast (Nat.choose_succ_succ (n+1+m) m)
    simp only [negBinPrefix,Finset.sum_range_succ (n:=m+1)]
    have hEq : (∑ k ∈ range (m+1),((n + 1 + k).choose k:ℝ)*z^k)*(1-z) =
        ∑ k ∈ range (m+1),((n+k).choose k:ℝ)*z^k-((n+1+m).choose m:ℝ)*z^(m+1) := ih
    rw [add_mul,hEq,pow_succ z (m+1),hPas]
    ring

theorem negBinPrefix_guard (n m : ℕ) {z : ℝ} (h0 : 0≤z) (h1 : z<1) :
    negBinPrefix n m z ≤ 1/(1-z)^(n+1) := by
  have hp : 0<1-z := sub_pos.mpr h1
  induction n with
  | zero =>
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    rw [Nat.zero_add,pow_one,negBinPrefix_zero_mul]
    exact sub_le_self _ (pow_nonneg h0 _)
  | succ n ih =>
    have h := negBinPrefix_succ_mul n m z
    have he : negBinPrefix (n+1) m z*(1-z) ≤ 1/(1-z)^(n+1) := by
      rw [h]
      exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))).trans ih
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    have h' := mul_le_mul_of_nonneg_right he (pow_nonneg hp.le (n+1))
    convert h' using 1
    · rw [pow_succ]
      ring
    · exact (div_mul_cancel₀ 1 (pow_ne_zero _ hp.ne')).symm

#print axioms negBinPrefix_succ_mul
#print axioms negBinPrefix_guard
end Response.SATModel.EnergyBridge

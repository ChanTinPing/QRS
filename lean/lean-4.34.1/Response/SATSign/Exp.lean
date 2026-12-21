module

public import Response.SATSign.Interval
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

/-! Elementary positive-argument exponential enclosure, on the same integer grid. -/
namespace Response.SATSign
open Finset

/-- The scaled Taylor coefficient rounded down at every recurrence step. -/
def expTerm (d u : ℤ) : ℕ → ℤ
  | 0 => d
  | n + 1 => expTerm d u n * u / (d * (n + 1 : ℕ))

/-- Include the term with exponent n. -/
def expLo (d u : ℤ) (n : ℕ) : ℤ :=
  match n with
  | 0 => expTerm d u 0
  | n+1 => expLo d u n + expTerm d u (n+1)

private theorem taylor_step (x : ℝ) (n : ℕ) :
    x ^ (n+1) / ((n+1).factorial : ℝ) =
      (x^n / (n.factorial : ℝ)) * (x / (n+1 : ℕ)) := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

theorem expTerm_error (d u : ℤ) (hd : 0 < d) (hu : 0 ≤ u)
    (hu' : 4*u ≤ d) (n : ℕ) :
    let x := (u : ℝ) / (d : ℝ)
    let a := (expTerm d u n : ℝ)
    let b := (d : ℝ) * (x ^ n / (n.factorial : ℝ))
    a ≤ b ∧ b ≤ a+2 := by
  dsimp
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu'R : 4 * (u : ℝ) ≤ (d : ℝ) := by exact_mod_cast hu'
  set x : ℝ := (u : ℝ) / (d : ℝ) with hxdef
  have hx : 0 ≤ x := div_nonneg huR hdR.le
  have hx' : x ≤ 1/4 := (div_le_iff₀ hdR).mpr (by linarith)
  induction n with
  | zero => simp [expTerm]
  | succ n ih =>
    have hn' : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
    have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by linarith
    have hq : (0 : ℝ) ≤ x / (n+1 : ℕ) := div_nonneg hx hn.le
    have hq' : x / (n+1 : ℕ) ≤ 1/4 := by
      apply (div_le_iff₀ hn).2
      linarith
    have hden : 0 < d * ((n+1 : ℕ) : ℤ) := by positivity
    have hcast : (↑(expTerm d u n * u) : ℝ) / (↑(d * ((n+1 : ℕ) : ℤ)) : ℝ) =
        (expTerm d u n : ℝ) * (x/(n+1 : ℕ)) := by
      simp only [Int.cast_mul, Int.cast_natCast, hxdef]
      ring
    have hfl := floor_le_div (expTerm d u n * u) hden
    have herr := div_sub_one_lt_floor (expTerm d u n * u) hden
    rw [hcast] at hfl herr
    rw [expTerm, taylor_step, ← mul_assoc]
    exact ⟨hfl.trans (mul_le_mul_of_nonneg_right ih.1 hq), by
      have h := mul_le_mul_of_nonneg_right ih.2 hq
      rw [add_mul] at h
      linarith⟩

theorem expLo_eq (d u : ℤ) (n : ℕ) :
    (expLo d u n : ℝ) = ∑ i ∈ range (n+1), (expTerm d u i : ℝ) := by
  induction n with
  | zero => simp [expLo]
  | succ n ih => rw [expLo, Int.cast_add, sum_range_succ, ih]

/-- Purely integer tail test. A correct certificate never assumes a float answer. -/
theorem expLo_bounds (d u : ℤ) (n : ℕ) (hd : 0 < d) (hu : 0 ≤ u)
    (hu' : 4*u ≤ d) (htail : d ≤ 4^(n+1) * ((n+1).factorial : ℤ)) :
    (Box.mk (expLo d u n) (expLo d u n + 2*(n+1 : ℕ) + 2)).Holds d
      (Real.exp ((u : ℝ)/(d : ℝ))) := by
  set x : ℝ := (u : ℝ)/(d : ℝ)
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hu) hd'.le
  have hx' : x ≤ 1/4 := by
    apply (div_le_iff₀ hd').2
    have : 4 * (u : ℝ) ≤ (d : ℝ) := by exact_mod_cast hu'
    linarith
  have htail' : (d : ℝ) ≤ 4^(n+1) * ((n+1).factorial : ℝ) := by exact_mod_cast htail
  have hf : 0 < ((n+1).factorial : ℝ) := by positivity
  have hbound : (d : ℝ) * (x^(n+1)/((n+1).factorial : ℝ)) ≤ 1 := by
    have hh : x^(n+1) ≤ (4⁻¹ : ℝ)^(n+1) := pow_le_pow_left₀ hx (by norm_num; exact hx') _
    rw [inv_pow] at hh
    have h4 : 0 < (4 : ℝ)^(n+1) := by positivity
    calc
      (d : ℝ) * (x^(n+1)/((n+1).factorial : ℝ)) ≤
          (d : ℝ) * ((4^(n+1) : ℝ)⁻¹/((n+1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hf.le) hd'.le
      _ = (d : ℝ) / ((4 : ℝ)^(n+1) * ((n+1).factorial : ℝ)) := by ring
      _ ≤ 1 := (div_le_one (mul_pos h4 hf)).2 htail'
  have hs := Real.sum_le_exp_of_nonneg hx (n+1)
  have hb := Real.exp_bound' hx (show x ≤ 1 by linarith) (show 0 < n+1 by omega)
  have hb' : Real.exp x ≤ ∑ m ∈ range (n+1), x^m / (m.factorial : ℝ) +
       2 * (x^(n+1) / ((n+1).factorial : ℝ)) := by
    apply hb.trans
    rw [add_le_add_iff_left]
    have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
    have hratio : (((n+1 : ℕ) : ℝ)+1)/((n+1 : ℕ) : ℝ) ≤ 2 := by
      exact (div_le_iff₀ hn).2 (by
        have hn1 : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n+1 by omega)
        linarith)
    calc
      _ = (x^(n+1)/((n+1).factorial : ℝ)) *
        ((((n+1 : ℕ) : ℝ)+1)/((n+1 : ℕ) : ℝ)) := by ring
      _ ≤ (x^(n+1)/((n+1).factorial : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left hratio (div_nonneg (pow_nonneg hx _) hf.le)
      _ = _ := mul_comm _ _
  change (expLo d u n : ℝ) ≤ (d : ℝ) * Real.exp x ∧
    (d : ℝ) * Real.exp x ≤ (↑(expLo d u n + 2 * ((n+1 : ℕ) : ℤ) + 2) : ℝ)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, expLo_eq]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hd'.le)
    rw [mul_sum]
    exact sum_le_sum fun i _ => (expTerm_error d u hd hu hu' i).1
  · have hh := mul_le_mul_of_nonneg_left hb' hd'.le
    have hsum : ∑ i ∈ range (n+1), (d : ℝ) * (x^i / (i.factorial : ℝ)) ≤
        ∑ i ∈ range (n+1), ((expTerm d u i : ℝ) + 2) :=
      sum_le_sum fun i _ => (expTerm_error d u hd hu hu' i).2
    rw [mul_add, mul_sum] at hh
    rw [sum_add_distrib] at hsum
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    rw [mul_left_comm (d : ℝ) 2] at hh
    linarith

end Response.SATSign

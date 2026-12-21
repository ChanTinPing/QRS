module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
@[expose] public section

open Nat Real
noncomputable section
namespace Response.Regular.LowDegree

/-- The factorial ratio for perfect matchings on 2m actual sockets. -/
def evenPairCount (m : ℕ) : ℝ := (Nat.factorial (2*m) : ℝ) / (2^m * (Nat.factorial m : ℝ))

def evenPairScale (m : ℕ) : ℝ := (((2*m : ℕ) : ℝ) / exp 1)^m

private theorem stirlingSeq_pos_of_pos {n : ℕ} (h : 0 < n) : 0 < Stirling.stirlingSeq n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact Stirling.stirlingSeq'_pos m

private theorem factorial_eq_stirlingSeq (n : ℕ) (hn : 0 < n) :
    (Nat.factorial n : ℝ) =
      Stirling.stirlingSeq n * (√(2*(n:ℝ)) * ((n:ℝ)/exp 1)^n) := by
  unfold Stirling.stirlingSeq
  rw [div_mul_cancel₀ _ (by positivity)]

theorem evenPairCount_stirling_ratio {m : ℕ} (hm : 0 < m) :
    evenPairCount m =
      (Stirling.stirlingSeq (2*m) / Stirling.stirlingSeq m) * √2 * evenPairScale m := by
  have hm2 : 0 < 2*m := Nat.mul_pos (by decide) hm
  have hcast : ((2*m : ℕ) : ℝ) = 2 * (m:ℝ) := by push_cast; rfl
  have hs : √(2*((2*m : ℕ) : ℝ)) = √2 * √(2*(m:ℝ)) := by
    rw [hcast,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hp : (((2*m : ℕ) : ℝ)/exp 1)^(2*m) =
      (2:ℝ)^m * (((m:ℝ)/exp 1)^m) * (((2*m : ℕ):ℝ)/exp 1)^m := by
    calc
      _ = (((2*m : ℕ):ℝ)/exp 1)^m * (((2*m : ℕ):ℝ)/exp 1)^m := by
        rw [two_mul m,pow_add]
      _ = _ := by
        nth_rewrite 1 [hcast,mul_div_assoc, mul_pow]
        rfl
  have sn : Stirling.stirlingSeq m ≠ 0 := (stirlingSeq_pos_of_pos hm).ne'
  unfold evenPairCount evenPairScale
  rw [factorial_eq_stirlingSeq (2*m) hm2, factorial_eq_stirlingSeq m hm,hs,hp]
  field_simp [sn]

/-- Uniform two-sided comparison, including the zero-class case. No
asymptotic or lower bound on a class size needs to be supplied. -/
theorem evenPairCount_uniform :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ m : ℕ, lo * evenPairScale m ≤ evenPairCount m ∧
        evenPairCount m ≤ hi * evenPairScale m := by
  obtain ⟨a,ha,hlo⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  let u := Stirling.stirlingSeq 1
  have hu : 0 < u := Stirling.stirlingSeq'_pos 0
  have bounds {n : ℕ} (hn : 0 < n) : a ≤ Stirling.stirlingSeq n ∧ Stirling.stirlingSeq n ≤ u := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨hlo m,Stirling.stirlingSeq'_antitone (Nat.zero_le m)⟩
  refine ⟨min 1 ((a/u)*√2), max 1 ((u/a)*√2), ?_, ?_, ?_⟩
  · exact lt_min zero_lt_one (by positivity)
  · exact zero_lt_one.trans_le (le_max_left _ _)
  intro m
  by_cases hm : m = 0
  · subst m
    simp only [evenPairScale,evenPairCount,Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,
      mul_one,div_one]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  · have hp : 0 < m := Nat.pos_of_ne_zero hm
    have hn : 0 < 2*m := Nat.mul_pos (by decide) hp
    have pairlo : a/u ≤ Stirling.stirlingSeq (2*m) / Stirling.stirlingSeq m :=
      div_le_div₀ (stirlingSeq_pos_of_pos hn).le (bounds hn).1 (stirlingSeq_pos_of_pos hp) (bounds hp).2
    have pairhi : Stirling.stirlingSeq (2*m) / Stirling.stirlingSeq m ≤ u/a :=
      div_le_div₀ hu.le (bounds hn).2 ha (bounds hp).1
    have pscale : 0 ≤ evenPairScale m := by unfold evenPairScale; positivity
    rw [evenPairCount_stirling_ratio hp]
    exact ⟨mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_right pairlo (sqrt_nonneg _))) pscale,
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right pairhi (sqrt_nonneg _)).trans
        (le_max_right _ _)) pscale⟩

/-- The same factorial count is the odd pairing product, including the
empty pairing. -/
theorem evenPairCount_eq_doubleFactorial (m : ℕ) :
    evenPairCount m = ((Nat.doubleFactorial (2*m-1)) : ℝ) := by
  by_cases hm : m = 0
  · subst m
    norm_num [evenPairCount,Nat.doubleFactorial]
  · have h := Nat.factorial_eq_mul_doubleFactorial (2*m-1)
    have e : 2*m-1+1 = 2*m := by omega
    rw [e,Nat.doubleFactorial_two_mul] at h
    unfold evenPairCount
    apply (div_eq_iff (by positivity)).2
    rw [mul_comm]
    exact_mod_cast (show (m * 2)! = (m * 2 - 1)‼ * (2 ^ m * m !) from by
      rw [Nat.mul_comm m 2, mul_comm ((2 * m - 1)‼)]
      exact h)

end Response.Regular.LowDegree

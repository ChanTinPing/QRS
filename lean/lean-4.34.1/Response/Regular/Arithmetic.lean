module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
@[expose] public section
open Polynomial
noncomputable section
namespace Response.Regular

/-- Polynomial counting words hitting all k specified letters, divided by k!.
In the last position either all k were already hit or a final missing letter is hit. -/
def cover : ℕ → ℕ → ℤ[X]
  | 0, j => X ^ j
  | _ + 1, 0 => 0
  | k + 1, j + 1 => (X - C (↑k + 1)) * cover (k+1) j + cover k j

theorem cover_zero {k j : ℕ} (h : j < k) : cover k j = 0 := by
  induction j generalizing k with
  | zero => cases k <;> simp_all [cover]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => rw [cover, ih (by omega), ih (by omega), mul_zero, zero_add]

theorem cover_degree (k j : ℕ) : (cover k j).natDegree ≤ j - k := by
  induction j generalizing k with
  | zero => cases k <;> simp [cover]
  | succ j ih =>
    cases k with
    | zero => simp [cover]
    | succ k =>
      rw [cover]
      refine (natDegree_add_le ..).trans (max_le ?_ (by simpa using ih k))
      by_cases h : j < k+1
      · simp [cover_zero h]
      · refine (natDegree_mul_le ..).trans ?_
        have t := natDegree_sub_le (X : ℤ[X]) (C ((k : ℤ) + 1))
        simp only [natDegree_C, natDegree_X, max_eq_left (Nat.zero_le 1)] at t
        have := ih (k+1)
        omega

/-- Number of words missing at least one colour in the rescaled alphabet. -/
def miss (k j : ℕ) (u : ℝ) : ℝ :=
  u^j - k.factorial * aeval u (cover k j)

def correction (m n : ℕ) : ℤ[X] :=
  C (m.factorial : ℤ) * ((X^2 - C ((m:ℤ) + 1)) * cover (m+1) n -
    X * cover (m+1) (n+1))

theorem correction_degree {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (correction m n).degree < n := by
  refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (show (correction m n).natDegree < n from ?_))
  unfold correction
  refine lt_of_le_of_lt (natDegree_C_mul_le ..) ?_
  refine lt_of_le_of_lt (natDegree_sub_le ..) (max_lt ?_ ?_)
  · by_cases h : n < m+1
    · simp [cover_zero h]; omega
    refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
    have t := natDegree_sub_le ((X : ℤ[X])^2) (C ((m : ℤ) + 1))
    simp only [natDegree_C, natDegree_X_pow, max_eq_left (Nat.zero_le 2)] at t
    have := cover_degree (m+1) n
    omega
  · refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
    rw [natDegree_X]
    have := cover_degree (m+1) (n+1)
    omega

theorem equation_fixed {m n : ℕ} {u : ℝ}
    (h : (u^2 - (m+1 : ℝ)) * miss (m+1) n u = u * miss (m+1) (n+1) u) :
    aeval u (X^n + correction m n) = 0 := by
  simp [correction]
  simp only [miss, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ u n] at h
  apply mul_left_cancel₀ (show (m:ℝ) + 1 ≠ 0 by positivity)
  linear_combination -h

/-- Warning I, §1. At a fixed point with k=m+1 and d=n+1 the rate cannot vanish. -/
theorem nonzero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {u : ℝ}
    (h : (u^2 - (m+1 : ℝ)) * miss (m+1) n u = u * miss (m+1) (n+1) u) :
    miss (m+1) (n+1) u ^ 2 ≠ (u^2 - (m+1 : ℝ)) ^ (n+1) := by
  intro hz
  have hu : IsIntegral ℤ u :=
    ⟨_, monic_X_pow_add (correction_degree hm hn), equation_fixed h⟩
  let A := integralClosure ℤ ℝ
  let x : A := ⟨u, hu⟩
  have hx : aeval x (X^n + correction m n) = 0 := by
    apply (show Function.Injective A.val from fun _ _ hxy => Subtype.ext hxy)
    rw [← aeval_algHom_apply, map_zero]
    exact equation_fixed h
  have hy : (x^(n+1) - ((m+1).factorial : A) * aeval x (cover (m+1) (n+1))) ^ 2 =
      (x^2 - ((m:A)+1)) ^ (n+1) := by
    apply (show Function.Injective A.val from fun _ _ hxy => Subtype.ext hxy)
    simp only [map_pow, map_sub, map_mul, map_natCast, map_add, map_one, ← aeval_algHom_apply]
    exact hz
  obtain ⟨P,hP,hmem⟩ := Ideal.exists_le_maximal (Ideal.span {(m:ℤ)}) (by
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    omega)
  obtain ⟨Q,hQ,hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) P
  let f := Ideal.Quotient.mk Q
  have hzero : f (m : A) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa using (Q.mem_of_liesOver P (m:ℤ)).mp (hmem (Ideal.subset_span (by simp)))
  have hfac : f (m.factorial : A) = 0 := by
    obtain ⟨a,ha⟩ := Nat.dvd_factorial (m := m) (by omega) le_rfl
    rw [ha, Nat.cast_mul, map_mul, hzero, zero_mul]
  have hred := congrArg f hx
  simp only [correction, map_add, map_mul, map_pow, map_zero, aeval_X, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast, hfac, zero_mul, add_zero] at hred
  have fx : f x = 0 := eq_zero_of_pow_eq_zero hred
  have hbad := congrArg f hy
  simp only [Nat.factorial_succ, Nat.cast_mul, map_sub, map_add, map_one, map_mul,
    map_pow, fx, hzero, hfac, zero_pow (Nat.succ_ne_zero _), mul_zero,
    zero_mul, sub_zero, zero_add, zero_sub] at hbad
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hbad.symm
end Response.Regular

module

public import Response.Regular.Occupancy
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Reconcile the finite ACG regular test with the project's occupancy
recursion. No random graph or interpolation statement is assumed here. -/

open Finset Real
noncomputable section
namespace Response.Regular.DotOuter

def missedSum (p : ℝ) (k d : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), (-1:ℝ)^i * (k.choose i:ℝ) * (1-(i:ℝ)*p)^d

theorem missedSum_degreeZero (p : ℝ) (k : ℕ) : missedSum p k 0 = (0:ℝ)^k := by
  have z := add_pow (-1:ℝ) (1:ℝ) k
  simpa [missedSum] using z.symm

theorem missedSum_colorsZero (p : ℝ) (d : ℕ) : missedSum p 0 d = 1 := by
  simp [missedSum]

theorem missedSum_step (p : ℝ) (k d : ℕ) :
    missedSum p (k+1) (d+1) =
      (1-((k+1:ℕ):ℝ)*p)*missedSum p (k+1) d +
        (((k+1:ℕ):ℝ)*p)*missedSum p k d := by
  have pad : (∑ i ∈ range ((k+1)+1), (-1:ℝ)^i * (k.choose i:ℝ) * (1-(i:ℝ)*p)^d) =
      ∑ i ∈ range (k+1), (-1:ℝ)^i * (k.choose i:ℝ) * (1-(i:ℝ)*p)^d := by
    rw [sum_range_succ]
    simp
  unfold missedSum
  rw [← pad, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp hi)
  have h0 := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_mul_succ_eq k i)
  simp only [Nat.cast_mul, Nat.cast_sub hi'] at h0
  rw [pow_succ]
  linear_combination -((-1:ℝ)^i * (1-(i:ℝ)*p)^d * p) * h0

theorem hit_closed (p : ℝ) (k d : ℕ) : hit p k d = missedSum p k d := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp [hit, missedSum_colorsZero]
    | succ k => simp [hit, missedSum_degreeZero]
  | succ d ih =>
    cases k with
    | zero => simp [hit, missedSum_colorsZero]
    | succ k =>
      rw [hit, missedSum_step, ih, ih]
      simp only [Nat.cast_add, Nat.cast_one]

def acgSigma (d k : ℕ) (α : ℝ) : ℝ :=
  log (1 - missedSum ((1-α)/(k:ℝ)) k d) -
    (d:ℝ)/2 * log (1 - (1-α)^2/(k:ℝ))

theorem acgSigma_hard (d k : ℕ) (hk : 0 < k) (p : ℝ) :
    acgSigma d k (1-(k:ℝ)*p) = log (Z p k d) - (d:ℝ)/2*log (q p k) := by
  have hk0 : (k:ℝ) ≠ 0 := (by exact_mod_cast hk : (0:ℝ) < k).ne'
  have h1 : (1-(1-(k:ℝ)*p))/(k:ℝ) = p := by field_simp; ring
  have h2 : 1-(1-(1-(k:ℝ)*p))^2/(k:ℝ) = q p k := by
    unfold q
    field_simp
    ring
  rw [acgSigma, h1, h2, ← hit_closed, Z]


/-- The conventional ACG indexing lists nonempty sets of missing colours. -/
theorem one_sub_missedSum (p : ℝ) (k d : ℕ) :
    1 - missedSum p k d =
      ∑ i ∈ range k, (-1:ℝ)^i * (k.choose (i+1):ℝ) * (1-((i+1:ℕ):ℝ)*p)^d := by
  unfold missedSum
  rw [sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul,
    sub_zero, one_pow, mul_one]
  simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
  ring

theorem acgSigma_paper (d k : ℕ) (α : ℝ) :
    acgSigma d k α =
      log (∑ i ∈ range k, (-1:ℝ)^i * (k.choose (i+1):ℝ) *
        (1-((i+1:ℕ):ℝ)*((1-α)/(k:ℝ)))^d) -
        (d:ℝ)/2 * log (1 - (1-α)^2/(k:ℝ)) := by
  unfold acgSigma
  rw [one_sub_missedSum]

#print axioms one_sub_missedSum
#print axioms acgSigma_paper
#print axioms hit_closed
#print axioms acgSigma_hard
end Response.Regular.DotOuter

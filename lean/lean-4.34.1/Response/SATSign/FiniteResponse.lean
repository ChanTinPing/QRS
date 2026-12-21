module

public import Response.SATSign.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! Two reductions for discrete certificates: collect signed coefficients
before charging shared uncertainties, and a weighted row witness. -/
namespace Response.SATSign

open Finset
open scoped BigOperators

theorem shared_radius {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : ι → κ → ℝ) (v r : κ → ℝ)
    (hv : ∀ j, |v j| ≤ r j) :
    |∑ i, a i * ∑ j, b i j * v j| ≤
     ∑ j, |∑ i, a i * b i j| * r j := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

theorem weighted_schur {ι : Type*} [Fintype ι]
    (B : ι → ι → ℝ) (w v : ι → ℝ) (q : ℝ)
    (hpos : ∀ i, 0 < w i) (hB : ∀ i j, 0 ≤ B i j)
    (hsym : ∀ i j, B i j = B j i)
    (hrow : ∀ i, ∑ j, B i j * w j ≤ q * w i) :
    ∑ i, ∑ j, B i j * v i * v j ≤ q * ∑ i, (v i)^2 := by
  let A : ι → ι → ℝ := fun i j => B i j * w i * w j
  let x : ι → ℝ := fun i => v i / w i
  have hAx : ∀ i j, A i j * x i * x j = B i j * v i * v j := by
    intro i j
    dsimp [A,x]
    field_simp [(hpos i).ne', (hpos j).ne']
  have hxx : ∀ i, (w i)^2 * (x i)^2 = (v i)^2 := by
    intro i
    dsimp [x]
    field_simp [(hpos i).ne']
  have hAsym : ∀ i j, A i j = A j i := by
    intro i j
    dsimp [A]
    rw [hsym i j]
    ring
  have hArow : ∀ i, ∑ j, A i j ≤ q * (w i)^2 := by
    intro i
    have h : (∑ j, A i j) = (w i) * ∑ j, B i j * w j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [A]
      ring
    rw [h]
    calc
      _ ≤ w i * (q*w i) := mul_le_mul_of_nonneg_left (hrow i) (hpos i).le
      _ = _ := by ring
  have hpairs : ∀ i j, 2 * (A i j * x i * x j) ≤ A i j * (x i)^2 + A i j * (x j)^2 := by
    intro i j
    have hh : 0 ≤ A i j := mul_nonneg (mul_nonneg (hB i j) (hpos i).le) (hpos j).le
    have hs := mul_nonneg hh (sq_nonneg (x i - x j))
    linarith
  have hswap : (∑ i, ∑ j, A i j * (x j)^2) = ∑ i, ∑ j, A i j * (x i)^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hAsym]
  have htwo := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun j _ => hpairs i j
  simp_rw [← mul_sum, sum_add_distrib] at htwo
  rw [hswap] at htwo
  simp_rw [← hAx]
  calc
    _ ≤ ∑ i, ∑ j, A i j * (x i)^2 := by linarith
    _ ≤ q * ∑ i, (v i)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [← sum_mul, ← hxx, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hArow i) (sq_nonneg _)

end Response.SATSign

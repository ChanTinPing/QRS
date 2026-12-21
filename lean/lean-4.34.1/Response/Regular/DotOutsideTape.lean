module

public import Response.Regular.DotOutsideBlend
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section

/-! Explicit exact one-step recursion for the annealed fair query programme. -/

open Finset
noncomputable section
namespace Response.Regular.DotOuter

def pricedBinomial (n : ℕ) (b : ℝ) (F : ℕ → ℝ) : ℝ :=
  (1/2:ℝ)^n * ∑ i ∈ range (n+1), (n.choose i:ℝ)*b^(n-i)*F i

theorem pricedBinomial_exact (n : ℕ) (b : ℝ) (F : ℕ → ℝ) :
    pricedBinomial n b F =
      ∑ i ∈ range (n+1), binWeight (1/2) n i * b^(n-i)*F i := by
  unfold pricedBinomial
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have ile : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hp : (1/2:ℝ)^n = (1/2:ℝ)^i * (1/2:ℝ)^(n-i) := by
    rw [←pow_add]
    congr 1
    omega
  rw [hp,binWeight,show (1:ℝ)-1/2=1/2 by norm_num]
  ring

theorem pricedBinomial_succ (n : ℕ) (b : ℝ) (F : ℕ → ℝ) :
    pricedBinomial (n+1) b F = pricedBinomial n b (fun i => (F (i+1)+b*F i)/2) := by
  let P : ℕ → ℝ := fun i => (n.choose i:ℝ)*b^(n-i)
  have shifted :
      (∑ i ∈ range (n+1), (n.choose (i+1):ℝ)*b^(n-i)*F (i+1)) + b^(n+1)*F 0 =
        ∑ i ∈ range (n+1), P i*(b*F i) := by
    conv_rhs => rw [sum_range_succ']
    have last_zero :
        ∑ i ∈ range (n+1), (n.choose (i+1):ℝ)*b^(n-i)*F (i+1) =
        ∑ i ∈ range n, (n.choose (i+1):ℝ)*b^(n-i)*F (i+1) := by rw [sum_range_succ]; simp
    rw [last_zero]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have ilt : i < n := mem_range.mp hi
      unfold P
      rw [show n-i = n-(i+1)+1 by omega,pow_succ]
      ring
    · simp [P,pow_succ,mul_assoc,mul_comm,mul_left_comm]
  have row :
      (∑ i ∈ range (n+2), ((n+1).choose i:ℝ)*b^(n+1-i)*F i) =
        ∑ i ∈ range (n+1), P i*(F (i+1)+b*F i) := by
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.choose_succ_succ',Nat.cast_add, Nat.choose_zero_right,
      Nat.cast_one,one_mul, Nat.sub_zero,add_mul,mul_add,sum_add_distrib]
    rw [add_assoc,shifted]
  unfold pricedBinomial
  rw [row,pow_succ]
  calc
    _ = (1/2:ℝ)^n*((∑ i ∈ range (n+1), P i*(F (i+1)+b*F i))/2) := by ring
    _ = _ := by
      rw [sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold P
      rw [mul_div_assoc]
#print axioms pricedBinomial_exact
#print axioms pricedBinomial_succ
end Response.Regular.DotOuter

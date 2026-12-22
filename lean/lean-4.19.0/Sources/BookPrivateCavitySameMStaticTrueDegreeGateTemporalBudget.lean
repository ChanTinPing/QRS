module

public import BookPrivateCavityDepth
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Field.GeomSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section

/-- Two independent ordered arms: their interleavings contribute a
binomial coefficient, and each physical candidate picks one of its
two children. Thus both arms together cost 4^m, not a second
independent trunk factor. -/
theorem degree_gate_two_arm_interleavings (m : ℕ) :
    (∑ k∈range (m+1),(m.choose k:ℝ)*(2:ℝ)^m)=(4:ℝ)^m := by
  rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,←mul_pow]
  norm_num

theorem degree_gate_trunk_and_arms_budget (m : ℕ) :
    (∑ k∈range (m+1),(2:ℝ)^k*(4:ℝ)^(m-k))≤2*(4:ℝ)^m := by
  have hK (k : ℕ) (hk : k∈range (m+1)) :
      (2:ℝ)^k*(4:ℝ)^(m-k)=(1/2:ℝ)^k*(4:ℝ)^m := by
    have hm : k≤m := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [show m=k+(m-k) from (Nat.add_sub_of_le hm).symm,pow_add]
    rw [show k + (m-k) - k=m-k by omega]
    rw [←mul_assoc,←mul_pow]
    norm_num
  calc
    _ = (∑ k∈range (m+1),(1/2:ℝ)^k)*(4:ℝ)^m := by
      rw [sum_mul]
      exact sum_congr rfl hK
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [geom_sum_eq (by norm_num : (1/2:ℝ)≠1)]
      norm_num
      have H : 0≤(1/2:ℝ)^(m+1) := by positivity
      linarith

theorem degree_gate_exponential_window_sum (A : Finset ℕ) (S : ℝ) (hS : 0≤S) :
    (∑ m∈A,(4*S)^m/(Nat.factorial m:ℝ))≤Real.exp (4*S) := by
  have H : HasSum (fun m : ℕ=>(4*S)^m/(Nat.factorial m:ℝ)) (Real.exp (4*S)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [←H.tsum_eq]
  exact H.summable.sum_le_tsum A (fun m _=>by positivity)

/-- Within the exact nested path expansion, the high-length remainder
has a tilted exponential bound instead of a worst full degree-to-depth
bound. The resulting polynomial factor is controlled by the threshold. -/
theorem degree_gate_two_arm_tail (A : Finset ℕ) (L : ℕ) (S : ℝ) (hS : 0≤S)
    (hA : ∀ m∈A,L≤m) :
    (∑ m∈A,(4*S)^m/(Nat.factorial m:ℝ))≤(1/2:ℝ)^L*Real.exp (8*S) := by
  have H : HasSum (fun m : ℕ=>(8*S)^m/(Nat.factorial m:ℝ)) (Real.exp (8*S)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  calc
    _ = ∑ m∈A,(1/2:ℝ)^m*((8*S)^m/(Nat.factorial m:ℝ)) := by
      apply sum_congr rfl
      intro m _
      rw [←mul_div_assoc,←mul_pow]
      ring
    _ ≤ ∑ m∈A,(1/2:ℝ)^L*((8*S)^m/(Nat.factorial m:ℝ)) := by
      exact sum_le_sum (fun m hm=>mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hA m hm)) (by positivity))
    _ ≤ _ := by
      rw [←mul_sum,←H.tsum_eq]
      exact mul_le_mul_of_nonneg_left (H.summable.sum_le_tsum A (fun m _=>by positivity)) (by positivity)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

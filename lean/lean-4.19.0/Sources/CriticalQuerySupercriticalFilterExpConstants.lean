module

public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

set_option maxHeartbeats 2000000 in
theorem native_filter_short_exp_interval :
    (246/10000:ℝ)≤Real.exp (-(3702/1000:ℝ)) ∧
    Real.exp (-(3698/1000:ℝ))≤249/10000 := by
  have hU := Real.exp_bound' (n:=8) (show (0:ℝ)≤1851/2000 by norm_num)
    (show (1851/2000:ℝ)≤1 by norm_num) (by norm_num)
  have hU' : Real.exp (1851/2000:ℝ)≤2524/1000 := by
    refine hU.trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  have hp := pow_le_pow_left₀ (Real.exp_nonneg _) hU' 4
  rw [←Real.exp_natCast_mul,Nat.cast_ofNat,show (4:ℝ)*(1851/2000:ℝ)=3702/1000 by norm_num] at hp
  have hL := (abs_sub_le_iff.mp (Real.exp_bound (n:=8)
    (show |(1849/2000:ℝ)|≤1 by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num))).2
  have hL' : (2520/1000:ℝ)≤Real.exp (1849/2000:ℝ) := by
    have hh : (2520/1000:ℝ)≤
        (∑ m∈range 8,(1849/2000:ℝ)^m/m.factorial)-
          |(1849/2000:ℝ)|^8*((8:ℕ).succ/(((8:ℕ).factorial:ℝ)*8)) := by
      rw [abs_of_nonneg (by norm_num)]
      norm_num [sum_range_succ,Nat.factorial]
    linarith only [hL,hh]
  have hLp := pow_le_pow_left₀ (show (0:ℝ)≤2520/1000 by norm_num) hL' 4
  rw [←Real.exp_natCast_mul,Nat.cast_ofNat,show (4:ℝ)*(1849/2000:ℝ)=3698/1000 by norm_num] at hLp
  constructor
  · rw [Real.exp_neg,inv_eq_one_div]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have hP := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤246/10000 by norm_num)
    norm_num at hP
    linarith only [hP]
  · rw [Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hP := mul_le_mul_of_nonneg_left hLp (show (0:ℝ)≤249/10000 by norm_num)
    norm_num at hP
    linarith only [hP]

#print axioms native_filter_short_exp_interval
end
end JSP960.CriticalQuery.FixedSample


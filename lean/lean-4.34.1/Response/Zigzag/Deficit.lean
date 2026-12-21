module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section
open Real
noncomputable section
namespace Response.Zigzag

theorem deficit {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : exp c = exp a + exp b - 1) : 0 ≤ a+b-c ∧ a+b-c ≤ a*b := by
  have he : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ht := convexOn_exp.2 (Set.mem_univ b) (Set.mem_univ 0)
    (exp_pos (-a)).le (sub_nonneg.mpr he) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at ht
  constructor
  · apply sub_nonneg.mpr
    apply exp_le_exp.mp
    rw [exp_add,hc]
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_exp ha)) (sub_nonneg.mpr (one_le_exp hb))]
  rw [sub_le_comm]
  apply exp_le_exp.mp
  have hm : b - a*b ≤ exp (-a) * b := by nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) hb]
  rw [add_sub_assoc,exp_add,hc]
  apply (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hm).trans ht) (exp_pos a).le).trans
  rw [exp_neg]
  field_simp
  linarith
end Response.Zigzag

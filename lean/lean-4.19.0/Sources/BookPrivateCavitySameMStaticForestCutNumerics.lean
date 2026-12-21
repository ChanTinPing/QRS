module

public import BookPrivateCavitySameMStaticForestPinEvent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter
open scoped Topology

noncomputable def logForestCut (n : ℝ) : ℕ := ⌈1000*Real.log n⌉₊

theorem logForestCut_branching (n : ℝ) (hn : 1≤n) :
    (117/125:ℝ)^(logForestCut n) ≤ n^(-64:ℝ) := by
  have hn₀ : 0<n := by linarith
  have hL : 0≤Real.log n := Real.log_nonneg hn
  have hb : 0<(117/125:ℝ) := by norm_num
  calc
    _ = (117/125:ℝ)^((logForestCut n:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (117/125:ℝ)^(1000*Real.log n) :=
      Real.rpow_le_rpow_of_exponent_ge hb (by norm_num) (Nat.le_ceil _)
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hb,Real.rpow_def_of_pos hn₀]
      apply Real.exp_le_exp.mpr
      have h := Real.log_le_sub_one_of_pos hb
      have hh : Real.log (117/125:ℝ)≤ -64/1000 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hh hL]

theorem logForestCut_mask_growth (m : ℝ) (hm : 0≤m) :
    Tendsto (fun n : ℝ=> (m*(logForestCut n:ℝ)+2)*fixedMaskQ n) atTop (𝓝 0) := by
  have h₁ := (isLittleO_log_rpow_atTop (show 0<(7/16:ℝ) by norm_num)).tendsto_div_nhds_zero
  have h₂ : Tendsto (fun n : ℝ=>fixedMaskQ n) atTop (𝓝 0) := by
    unfold fixedMaskQ
    rw [show (-7/16:ℝ)=-(7/16) by ring]
    exact tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)
  have hs := (h₁.const_mul (1000*m)).add (h₂.const_mul (m+2))
  simp only [mul_zero,add_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with n hN
    have hn : 0≤n := by linarith
    have hCut : (logForestCut n:ℝ)≤1000*Real.log n+1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.log_nonneg hN))).le
    have hQ : 0≤fixedMaskQ n := Real.rpow_nonneg hn _
    have hBound := mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hCut hm) 2) hQ
    refine hBound.trans_eq ?_
    unfold fixedMaskQ
    rw [show (-7/16:ℝ)=-(7/16) by ring,Real.rpow_neg hn]
    ring

end JSP960.BookPrivateCavity.SameM

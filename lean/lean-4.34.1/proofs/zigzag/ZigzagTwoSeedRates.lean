module

public import ZigzagTwoSeedSmall
public import ZigzagTwoSeedNearSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-! Power rates of the two-seed extension in the peak window. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {u b : ℕ → ℕ} {a : ℝ}

theorem smallSeedRatio_order (h : Peak u b a) :
    OrderAt u (fun i => smallSeedRatio (u i) (b i)) (-1) := by
  have ho := ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)).mul (h.small.nat 2)).div h.denominator
  norm_num at ho
  exact ho

theorem middleSeedRatio_order (h : Peak u b a) :
    OrderAt u (fun i => middleSeedRatio (u i) (b i)) (-(1/5)) := by
  have ho := (smallSeedRatio_order h).mul (h.dyadic.power (2/5))
  norm_num at ho
  apply ho.cong
  filter_upwards with i
  unfold middleSeedRatio
  rw [← Real.rpow_natCast (2:ℝ) (b i),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (b i:ℝ)]

theorem twoSeedSmallBudget_order (h : Peak u b a) :
    OrderAt u (fun i => twoSeedSmallBudget (u i) (b i)) (-2) := by
  have r := ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2^45)).mul ((smallSeedRatio_order h).nat 2)).add
    ((middleSeedRatio_order h).nat 11) h.large
  have v := (h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).mul r
  norm_num at v
  convert v using 1
  funext i
  norm_num [twoSeedSmallBudget]

theorem nearSeedRatio_order (h : Peak u b a) :
    OrderAt u (fun i => nearSeedRatio (u i) (b i)) (-(4/5)) := by
  have den := (h.dyadic.power (9/10)).div (OrderAt.fixed h.large (show 0 < (2:ℝ)^(1/2:ℝ) by positivity))
  have v := (h.small.mul (OrderAt.base h.large)).div den
  norm_num at v
  apply v.cong
  filter_upwards with i
  unfold nearSeedRatio
  rw [← Real.rpow_natCast (2:ℝ) (b i),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (b i:ℝ),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2),mul_comm (b i:ℝ) (9/10:ℝ)]

theorem exclusiveBudget_order (h : Peak u b a) :
    OrderAt u (fun i => exclusiveBudget (b i)) 0 := by
  have small := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp h.big
  have h₀ : Tendsto (fun i => (log (b i))^2/log (u i)) atTop (𝓝 0) := by
    have h₁ := (small.pow 2).mul h.size
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at h₁
    apply h₁.congr'
    filter_upwards [h.small.pos] with i hi
    simp only [Function.comp_apply,div_pow,← sqrt_eq_rpow,sq_sqrt hi.le]
    exact div_mul_div_cancel₀ hi.ne'
  have core : OrderAt u (fun i => exp ((log (b i))^2/log 2)) 0 := by
    refine ⟨Eventually.of_forall fun i => exp_pos _,?_⟩
    have v := h₀.div_const (log 2)
    rw [zero_div] at v
    apply v.congr
    intro i
    rw [log_exp,div_right_comm]
  have v := (h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).mul core
  simpa only [exclusiveBudget,max_self,zero_add] using v

end Response.Zigzag.Replica.FibreRepair

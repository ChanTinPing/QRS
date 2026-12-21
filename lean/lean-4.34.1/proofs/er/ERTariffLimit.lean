module

public import ERTariffBound
@[expose] public section

/-! Vanishing normalized tariff at the fixed alphabet and block size. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

private theorem log_tail : Tendsto (fun x : ℝ => |log x| *x⁻¹) atTop (𝓝 0) := by
  have t := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp only [abs_of_nonneg (log_nonneg hx),Real.rpow_one,div_eq_mul_inv]

theorem slack_limit (h : ℕ) (C p : ℝ) :
    Tendsto (billSlack h C p) atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have b := log_tail
  have g : Tendsto (fun x : ℝ => SATGraph.price (x^(40*h)) x⁻¹*x⁻¹)
      atTop (𝓝 0) := by
    have z := (a.add (b.const_mul ((40*h:ℕ):ℝ))).add b
    simp only [mul_zero,add_zero] at z
    refine z.congr fun x => ?_
    rw [SATGraph.price,log_inv,abs_neg,log_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (40*h))]
    ring
  have f : Tendsto (fun x : ℝ => SATGraph.price C x⁻¹*x⁻¹) atTop (𝓝 0) := by
    have z := (a.const_mul (1+|log C|)).add b
    simp only [mul_zero,add_zero] at z
    refine z.congr fun x => ?_
    rw [SATGraph.price,log_inv,abs_neg]
    ring
  have lim := (((g.const_mul (C*(2*h+2*(h:ℝ)^2+h))).add a).const_mul 2).add
    (((f.const_mul (C*h*(2/p))).add a).const_mul 2)
  simp only [mul_zero,add_zero] at lim
  refine lim.congr fun x => ?_
  unfold billSlack SATGraph.recost
  ring

#print axioms slack_limit
end Response.ERLower.Macro

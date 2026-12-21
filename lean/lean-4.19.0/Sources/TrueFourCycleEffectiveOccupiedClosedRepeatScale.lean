module

public import TrueFourCycleEffectiveOccupiedClosedRepeatBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set Filter Asymptotics
open scoped BigOperators Topology
noncomputable section

theorem effective_log_squared_short_growth {γ : ℝ} (hγ : 0<γ) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, (m:ℝ)≤(Real.log x)^2 →
      (1+x^(-γ))^m≤(2:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hγ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ=>(Real.log x)^2*x^(-γ)) atTop (𝓝 0) := by
    refine h.congr' ((eventually_ge_atTop (0:ℝ)).mono fun x hx=>?_ )
    dsimp only
    simp only [Real.rpow_neg hx,div_eq_mul_inv]
    exact congrArg (fun y : ℝ=>y*(x^γ)⁻¹) (Real.rpow_natCast _ 2)
  filter_upwards [h2 (Iic_mem_nhds (Real.log_pos (by norm_num : (1:ℝ)<2))),eventually_ge_atTop (0:ℝ)]
    with x hL hx m hm
  have hε : 0≤x^(-γ) := Real.rpow_nonneg hx _
  have hE (n : ℕ) : Real.exp (x^(-γ))^n=Real.exp ((n:ℝ)*x^(-γ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,←Real.exp_add]
      push_cast
      congr 1
      ring
  calc
    _ ≤ Real.exp (x^(-γ))^m :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (x^(-γ))) _
    _ = _ := hE m
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hm hε).trans hL)
    _ = 2 := Real.exp_log (by norm_num)

#print axioms effective_log_squared_short_growth
end
end JSP960.TrueFourCycle


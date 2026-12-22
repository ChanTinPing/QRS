module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
noncomputable section

theorem effective_half_exp_integral {a : ℝ} (_ha : 0≤a) :
    (∫ x in (0:ℝ)..a, Real.exp (-x/2))≤2 := by
  have hD (x : ℝ) : HasDerivAt (fun y=>-2*Real.exp (-y/2)) (Real.exp (-x/2)) x := by
    have hLinear : HasDerivAt (fun y : ℝ => -y / 2) ((-1:ℝ) / 2) x :=
      ((hasDerivAt_id x).neg).div_const 2
    convert hLinear.exp.const_mul (-2) using 1
    ring
  have hI : IntervalIntegrable (fun x=>Real.exp (-x/2)) volume 0 a :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt (fun x _=>hD x) hI]
  simp only [neg_zero,zero_div,Real.exp_zero,mul_one]
  nlinarith [Real.exp_pos (-a/2)]

/-- Pointwise unsigned mixed horizons can be separated by half rates;
the two finite integrals each have constant mass at most 2. -/
theorem effective_unsigned_vertex_kernel_separable (a b x y : ℝ) :
    Real.exp ((a-x)+(b-y)+min x y) ≤
      Real.exp (a+b) * Real.exp (-x/2) * Real.exp (-y/2) := by
  rw [←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases le_total x y with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

set_option maxHeartbeats 600000 in
theorem effective_unsigned_vertex_envelope_recovered {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..b,
         Real.exp ((a-x)+(b-y)+min x y)) ≤ 4*Real.exp (a+b) := by
  have hHalfX : IntervalIntegrable (fun x=>Real.exp (-x/2)) volume 0 a :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).intervalIntegrable _ _
  have hHalfY : IntervalIntegrable (fun x=>Real.exp (-x/2)) volume 0 b :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).intervalIntegrable _ _
  have hIn (x : ℝ) :
      (∫ y in (0:ℝ)..b,Real.exp ((a-x)+(b-y)+min x y)) ≤
      Real.exp (a+b) * Real.exp (-x/2) * 2 := by
    calc
      _ ≤ ∫ y in (0:ℝ)..b, (Real.exp (a+b) * Real.exp (-x/2))*Real.exp (-y/2) :=
        integral_mono_on hb
          ((by fun_prop : Continuous (fun y=>Real.exp ((a-x)+(b-y)+min x y))).intervalIntegrable _ _)
          (hHalfY.const_mul _) (fun y _=>effective_unsigned_vertex_kernel_separable a b x y)
      _ = (Real.exp (a+b) * Real.exp (-x/2))*(∫ y in (0:ℝ)..b,Real.exp (-y/2)) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (effective_half_exp_integral hb) (by positivity)
  calc
    _ ≤ ∫ x in (0:ℝ)..a, Real.exp (a+b) * Real.exp (-x/2) * 2 := by
      apply integral_mono_on ha
      · apply Continuous.intervalIntegrable
        apply continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      · exact (hHalfX.const_mul _).mul_const _
      · exact fun x _=>hIn x
    _ = (Real.exp (a+b) * (∫ x in (0:ℝ)..a,Real.exp (-x/2)))*2 := by
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
    _ ≤ 4*Real.exp (a+b) := by
      have h := mul_le_mul_of_nonneg_left (effective_half_exp_integral ha) (Real.exp_pos (a+b)).le
      linarith

#print axioms effective_unsigned_vertex_envelope_recovered
end
end JSP960.TrueFourCycle

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
noncomputable section
set_option maxHeartbeats 600000 in
theorem effective_mixed_signed_vertex_scalar {a b U : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hau : a≤U) :
    (∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..b, Real.exp (min x y)) ≤ a*b*Real.exp U := by
  have hIn (x : ℝ) (hx : x∈Icc 0 a) :
      (∫ y in (0:ℝ)..b, Real.exp (min x y))≤b*Real.exp U := by
    calc
      _ ≤ ∫ _y : ℝ in (0:ℝ)..b, Real.exp U := by
        apply integral_mono_on hb
        · exact (Real.continuous_exp.comp (continuous_const.min continuous_id)).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · intro y _
          exact Real.exp_le_exp.mpr ((min_le_left _ _).trans (hx.2.trans hau))
      _ = _ := by simp [intervalIntegral.integral_const]
  calc
    _ ≤ ∫ _x : ℝ in (0:ℝ)..a, b*Real.exp U := by
      apply integral_mono_on ha
      · apply Continuous.intervalIntegrable
        apply continuous_parametric_intervalIntegral_of_continuous'
        fun_prop
      · exact intervalIntegrable_const
      · exact hIn
    _ = _ := by simp [intervalIntegral.integral_const,mul_assoc]; ring

theorem effective_mixed_signed_factor_scalar {m U : ℝ} (hm : m≤U) :
    (∫ x in (0:ℝ)..m,Real.exp x) ≤ Real.exp U := by
  rw [integral_exp,Real.exp_zero]
  linarith [Real.exp_le_exp.mpr hm]

theorem effective_mixed_unsigned_factor_scalar (a b m : ℝ) :
    (∫ x in (0:ℝ)..m,Real.exp (a+b-x)) ≤ Real.exp (a+b) := by
  have hD (x : ℝ) : HasDerivAt (fun y=> -Real.exp (a+b-y)) (Real.exp (a+b-x)) x := by
    have hLinear : HasDerivAt (fun y : ℝ => a+b-y) (-1) x := by
      change HasDerivAt ((fun _ : ℝ => a+b) - id) _ x
      simpa using (hasDerivAt_const x (a+b)).sub (hasDerivAt_id x)
    change HasDerivAt (-(fun y : ℝ => Real.exp (a+b-y))) _ x
    simpa using hLinear.exp.neg
  have hI : IntervalIntegrable (fun x=>Real.exp (a+b-x)) volume 0 m :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt (fun x _=>hD x) hI]
  simp only [sub_zero]
  linarith [Real.exp_pos (a+b-m)]

#print axioms effective_mixed_signed_vertex_scalar
#print axioms effective_mixed_unsigned_factor_scalar
end
end JSP960.TrueFourCycle

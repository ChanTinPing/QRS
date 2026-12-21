module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set
noncomputable section

/-- The signed trunk, after cancellation, has total absolute mass at
most one half. Its sign, and not the unsigned path envelope, determines
the integrable kernel. -/
theorem off_fresh_signed_trunk_mass (S : ℝ) (_hS : 0≤S) :
    (∫ u in (0:ℝ)..S, Real.exp (-2*(S-u))) =
      (1-Real.exp (-2*S))/2 := by
  have hD (u : ℝ) :
      HasDerivAt (fun t : ℝ=> Real.exp (-2*(S-t))/2)
        (Real.exp (-2*(S-u))) u := by
    have hL : HasDerivAt (fun t : ℝ=> -2*(S-t)) 2 u := by
      convert ((hasDerivAt_const u (S:ℝ)).sub (hasDerivAt_id u)).const_mul (-2) using 1
      norm_num
    convert hL.exp.div_const 2 using 1
    ring
  have hC : Continuous (fun u : ℝ=> Real.exp (-2*(S-u))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=> hD x)
    (hC.intervalIntegrable 0 S)]
  simp
  ring

/-- Model the retained long arm as exp(-2u) minus the finite short
polynomial. Only the latter is charged a polynomial bound. A short
local statistic is not identified with this homogeneous polynomial. -/
theorem off_fresh_signed_long_arm_trunk (S P : ℝ) (hS : 0≤S) (hP : 0≤P)
    (short : ℝ→ℝ) (hC : Continuous short)
    (hShort : ∀ u∈Icc 0 S, |short u|≤P) :
    |∫ u in (0:ℝ)..S, (-Real.exp (-2*(S-u)))*(Real.exp (-2*u)-short u)|≤
      (1+P)/2 := by
  let K : ℝ→ℝ := fun u=> Real.exp (-2*(S-u))
  let F : ℝ→ℝ := fun u=> -K u*(Real.exp (-2*u)-short u)
  have hF : Continuous F := by dsimp [F,K]; fun_prop
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hB : Continuous (fun u=> (1+P)*K u) := continuous_const.mul hK
  have hpoint (u : ℝ) (hu : u∈Icc 0 S) : |F u|≤(1+P)*K u := by
    have hku : 0≤K u := Real.exp_nonneg _
    have he : Real.exp (-2*u)≤1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hu.1])
    have he' : |Real.exp (-2*u)|≤1 := by rw [abs_of_nonneg (Real.exp_nonneg _)]; exact he
    dsimp [F]
    rw [abs_mul,abs_neg,abs_of_nonneg hku,mul_comm (1+P)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add he' (hShort u hu))) hku
  calc
    _ ≤ ∫ u in (0:ℝ)..S, |F u| := intervalIntegral.abs_integral_le_integral_abs hS
    _ ≤ ∫ u in (0:ℝ)..S, (1+P)*K u :=
      intervalIntegral.integral_mono_on hS (hF.abs.intervalIntegrable _ _) (hB.intervalIntegrable _ _) hpoint
    _ = (1+P)*((1-Real.exp (-2*S))/2) := by
      unfold K
      rw [intervalIntegral.integral_const_mul,off_fresh_signed_trunk_mass S hS]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (show (1-Real.exp (-2*S))/2≤1/2 by
        linarith [Real.exp_nonneg (-2*S)]) (by linarith)).trans_eq
      ring

#print axioms off_fresh_signed_trunk_mass
#print axioms off_fresh_signed_long_arm_trunk
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffFreshSignedClockCut
public import TrueFourCycleIndependentOffFreshSignedTrunk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open scoped BigOperators
noncomputable section

def offFreshArmTaylor (J : ℕ) (u : ℝ) : ℝ :=
  ∑ m∈range J,(-2*u)^m/(Nat.factorial m:ℝ)

theorem off_fresh_arm_taylor_continuous (J : ℕ) : Continuous (offFreshArmTaylor J) := by
  unfold offFreshArmTaylor
  fun_prop

/-- In the nonempty common trunk the last scheduled shared positive
clock is counted once. First rate one and remaining rate two yield
the single negative exponential after summation. -/
theorem off_fresh_signed_trunk_cut_error (S u : ℝ) (hu : u≤S) (J : ℕ) :
    |(-offFreshArmTaylor J (S-u))-(-Real.exp (-2*(S-u)))| ≤
      (1/2:ℝ)^J*Real.exp (4*(S-u)) := by
  have h := off_fresh_signed_exp_cut_error (2*(S-u)) (by linarith) J
  rw [show -offFreshArmTaylor J (S-u)- -Real.exp (-2*(S-u)) =
    Real.exp (-2*(S-u))-offFreshArmTaylor J (S-u) by ring]
  simpa only [offFreshArmTaylor,show -(2*(S-u))= -2*(S-u) by ring,
    show 2*(2*(S-u))=4*(S-u) by ring] using h

set_option maxHeartbeats 1100000 in
/-- Restrict the arm Taylor sum to long degrees by subtracting the short
model polynomial. The exact physical short response is a distinct
local field; it is never part of this comparison. -/
theorem off_fresh_signed_finite_long_trunk
    (S P : ℝ) (hS : 0≤S) (hP : 0≤P) (j J : ℕ)
    (hShort : ∀ u∈Icc 0 S,|offFreshArmTaylor j u|≤P) :
    |∫ u in (0:ℝ)..S, (-Real.exp (-2*(S-u)))*
        (offFreshArmTaylor J u-offFreshArmTaylor j u)|≤
      (1+P)/2+((1/2:ℝ)^J*Real.exp (4*S))/2 := by
  let K : ℝ→ℝ := fun u => Real.exp (-2*(S-u))
  let A := offFreshArmTaylor J
  let B := offFreshArmTaylor j
  let F : ℝ→ℝ := fun u=> -K u*(Real.exp (-2*u)-B u)
  let E : ℝ→ℝ := fun u=> -K u*(A u-Real.exp (-2*u))
  let d : ℝ := (1/2:ℝ)^J*Real.exp (4*S)
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hA : Continuous A := off_fresh_arm_taylor_continuous _
  have hBc : Continuous B := off_fresh_arm_taylor_continuous _
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hKD : Continuous (fun u=>d*K u) := continuous_const.mul hK
  have hd : 0≤d := by dsimp [d]; positivity
  have hPt (u : ℝ) (hu : u∈Icc 0 S) : |E u|≤d*K u := by
    have h := off_fresh_signed_exp_cut_error (2*u) (by linarith [hu.1]) J
    have h' : |A u-Real.exp (-2*u)|≤d := by
      rw [abs_sub_comm]
      change |Real.exp (-2*u)-(∑ m∈range J,(-2*u)^m/(Nat.factorial m:ℝ))|≤d
      rw [show -(2*u)= -2*u by ring] at h
      refine h.trans ?_
      dsimp [d]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2])) (by positivity)
    dsimp [E]
    rw [abs_mul,abs_neg,abs_of_nonneg (Real.exp_nonneg _),mul_comm d]
    exact mul_le_mul_of_nonneg_left h' (Real.exp_nonneg _)
  have hIE : |∫ u in (0:ℝ)..S, E u|≤d/2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hS).trans ?_
    refine (intervalIntegral.integral_mono_on hS (hE.abs.intervalIntegrable _ _)
      (hKD.intervalIntegrable _ _) hPt).trans ?_
    unfold K
    rw [intervalIntegral.integral_const_mul,off_fresh_signed_trunk_mass S hS]
    nlinarith only [mul_nonneg hd (Real.exp_nonneg (-2*S))]
  have hEq : (fun u=> -K u*(A u-B u)) = fun u=>F u+E u := by
    funext u
    dsimp [A,B,E,F]
    ring
  change |∫ u in (0:ℝ)..S,-K u*(A u-B u)|≤_
  rw [hEq,intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hE.intervalIntegrable _ _)]
  exact (abs_add_le _ _).trans (add_le_add
    (off_fresh_signed_long_arm_trunk S P hS hP B hBc hShort) hIE)

#print axioms off_fresh_signed_trunk_cut_error
#print axioms off_fresh_signed_finite_long_trunk
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

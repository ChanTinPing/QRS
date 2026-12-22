module

public import TrueFourCycleIndependentOffFreshFiniteBothClocks
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

def offFreshDividedPower (m : ℕ) (x : ℝ) : ℝ := x^m/(Nat.factorial m:ℝ)

theorem off_fresh_divided_power_continuous (m : ℕ) : Continuous (offFreshDividedPower m) := by
  unfold offFreshDividedPower
  fun_prop

theorem off_fresh_divided_power_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (offFreshDividedPower (m+1)) (offFreshDividedPower m x) x := by
  have hD := ((hasDerivAt_id x).pow (m+1)).div_const (Nat.factorial (m+1):ℝ)
  change HasDerivAt (offFreshDividedPower (m+1))
    (((m+1:ℕ):ℝ) * x^m * 1 / (Nat.factorial (m+1):ℝ)) x at hD
  have hDerivative : ((m+1:ℕ):ℝ) * x^m * 1 / (Nat.factorial (m+1):ℝ) =
      offFreshDividedPower m x := by
    unfold offFreshDividedPower
    simp only [Nat.factorial_succ, Nat.cast_mul, mul_one]
    have hm : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
    have hfac : (Nat.factorial m:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    field_simp [hm, hfac]
  exact hDerivative ▸ hD

set_option maxHeartbeats 1100000 in
/-- Exact convolution of the two factorial volumes in the log
clock. Thus the marked last trunk birth accounts for the +1 in
total depth, and there is no extra choose factor across that cut. -/
theorem off_fresh_divided_power_convolution (S : ℝ) (hS : 0≤S) (j m : ℕ) :
    (∫ u in (0:ℝ)..S, offFreshDividedPower j (S-u)*offFreshDividedPower m u) =
      offFreshDividedPower (j+m+1) S := by
  induction j generalizing m with
  | zero =>
    simp only [offFreshDividedPower,zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
    change (∫ u in (0:ℝ)..S,offFreshDividedPower m u)=offFreshDividedPower (m+1) S
    rw [integral_eq_sub_of_hasDerivAt_of_le hS
      (off_fresh_divided_power_continuous (m+1)).continuousOn
      (fun x _ => off_fresh_divided_power_deriv m x)
      ((off_fresh_divided_power_continuous m).intervalIntegrable _ _)]
    simp [offFreshDividedPower]
  | succ j ih =>
    let u (x : ℝ) := offFreshDividedPower (j+1) (S-x)
    let v (x : ℝ) := offFreshDividedPower (m+1) x
    let u' (x : ℝ) := -offFreshDividedPower j (S-x)
    let v' := offFreshDividedPower m
    have hU (x : ℝ) : HasDerivAt u (u' x) x := by
      have h := (off_fresh_divided_power_deriv j (S-x)).comp x
        ((hasDerivAt_const x S).sub (hasDerivAt_id x))
      simpa [u,u',Function.comp_def] using h
    have hV (x : ℝ) : HasDerivAt v (v' x) x := off_fresh_divided_power_deriv m x
    have hUc : Continuous u' := ((off_fresh_divided_power_continuous j).comp
      (continuous_const.sub continuous_id)).neg
    have hVc : Continuous v' := off_fresh_divided_power_continuous m
    have hP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a:=(0:ℝ)) (b:=S) (fun x _ =>hU x) (fun x _=>hV x)
      (hUc.intervalIntegrable _ _) (hVc.intervalIntegrable _ _)
    have hTop : u S=0 := by simp [u,offFreshDividedPower]
    have hBot : v 0=0 := by simp [v,offFreshDividedPower]
    rw [hTop,hBot,zero_mul,mul_zero,sub_zero,zero_sub] at hP
    have hNeg : (∫ x in (0:ℝ)..S, u' x*v x) = -(∫ x in (0:ℝ)..S,
        offFreshDividedPower j (S-x)*offFreshDividedPower (m+1) x) := by
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      simp [u',v,neg_mul]
    rw [hNeg,neg_neg] at hP
    change (∫ x in (0:ℝ)..S,u x*v' x)=offFreshDividedPower (j+1+m+1) S
    rw [hP,ih (m+1)]
    congr 1
    omega

#print axioms off_fresh_divided_power_convolution
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

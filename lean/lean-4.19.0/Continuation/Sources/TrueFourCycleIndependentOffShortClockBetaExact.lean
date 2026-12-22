module

public import TrueFourCycleIndependentOffShortActualFiniteRowExpandPorts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Set
open scoped Interval
noncomputable section

private def shortDP (m : ℕ) (u : ℝ) : ℝ := u^m/(m.factorial:ℝ)

private theorem shortDP_cont (m : ℕ) : Continuous (shortDP m) := by
  unfold shortDP
  fun_prop

private theorem shortDP_succ_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (shortDP (m+1)) (shortDP m x) x := by
  have h := ((hasDerivAt_id x).pow (m+1)).div_const ((m+1).factorial:ℝ)
  change HasDerivAt (shortDP (m+1))
    ((m+1:ℕ)*x^(m+1-1)*1/((m+1).factorial:ℝ)) x at h
  rw [Nat.add_sub_cancel,mul_one,Nat.factorial_succ,Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0)] at h
  exact h

private theorem shortDP_back (k : ℕ) (S x : ℝ) :
    HasDerivAt (fun u=>-shortDP (k+1) (S-u)) (shortDP k (S-x)) x := by
  have h := ((shortDP_succ_deriv k (S-x)).comp x ((hasDerivAt_const x S).sub
    (hasDerivAt_id x))).neg
  simp only [Function.comp_def,zero_sub,mul_neg,mul_one,neg_neg] at h
  exact h

/-- Exact beta convolution of the two clock divided powers, also at
zero horizon. There is no upper bound or lost combinatorial factor. -/
theorem off_short_clock_beta_exact (S : ℝ) (m k : ℕ) :
    (∫ u in (0:ℝ)..S,(S-u)^k/(k.factorial:ℝ)*(u^m/(m.factorial:ℝ))) =
      S^(k+m+1)/((k+m+1).factorial:ℝ) := by
  change (∫ u in (0:ℝ)..S,shortDP k (S-u)*shortDP m u)=shortDP (k+m+1) S
  induction m generalizing k with
  | zero =>
    simp only [Nat.add_zero]
    calc
      _ = ∫ u in (0:ℝ)..S,shortDP k (S-u) := by simp [shortDP]
      _ = -shortDP (k+1) (S-S) - (-shortDP (k+1) (S-0)) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f:=fun u=>-shortDP (k+1) (S-u)) (f':=fun u=>shortDP k (S-u))
        · intro x _
          exact shortDP_back k S x
        · exact ((shortDP_cont k).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
      _ = _ := by simp [shortDP, pow_succ]
  | succ m ih =>
    let U := shortDP (m+1)
    let V := fun u => -shortDP (k+1) (S-u)
    have hU : ContinuousOn U (Set.uIcc 0 S) := (shortDP_cont (m+1)).continuousOn
    have hV : Continuous V := ((shortDP_cont (k+1)).comp
      (continuous_const.sub continuous_id)).neg
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a:=0) (b:=S) (u:=U) (v:=V) (u':=shortDP m) (v':=fun u=>shortDP k (S-u)) hU hV.continuousOn
      (fun x _=>shortDP_succ_deriv m x) (fun x _=>shortDP_back k S x)
      ((shortDP_cont m).intervalIntegrable _ _)
      (((shortDP_cont k).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    have hS : V S = 0 := by simp [V,shortDP,pow_succ]
    have h0 : U 0 = 0 := by simp [U,shortDP,pow_succ]
    rw [hS,h0,mul_zero,zero_mul,sub_self,zero_sub] at h
    calc
      _ = ∫ u in (0:ℝ)..S,U u * shortDP k (S-u) := by
        apply intervalIntegral.integral_congr
        intro u _
        exact mul_comm _ _
      _ = ∫ u in (0:ℝ)..S,shortDP (k+1) (S-u)*shortDP m u := by
        rw [h, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro u _
        unfold V
        ring
      _ = _ := by
        rw [ih]
        congr 1
        omega

end
end JSP960.TrueFourCycle

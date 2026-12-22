module

public import SATDotJointCompact
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

/-! Literal equality to the integer coefficient used by the optimizer:
the analytic code uses factorials; the Python verifier uses comb. -/
namespace Response.SATSign.DotMoment

private theorem central_fact (n : ℕ) :
    (2*n).choose n * n.factorial^2 = (2*n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at h
  simpa only [pow_two,Nat.mul_assoc] using h

theorem betaUnits_choose (s t : ℕ) : betaUnits s t =
    (10^18*(2*(s+1)).choose (s+1)*(2*t).choose t)/(2*(s+2)*4^(s+1+t)) := by
  let p := ((s+1).factorial)^2*(t.factorial)^2
  have hf := Nat.factorial_pos (s+1)
  have hg := Nat.factorial_pos t
  have hp : 0<p := by dsimp [p]; positivity
  have hn : betaNumerator s t =
      (10^18*(2*(s+1)).choose (s+1)*(2*t).choose t)*p := by
    unfold betaNumerator
    rw [← central_fact (s+1), ← central_fact t]
    unfold p
    ring
  have hd : betaDenominator s t = (2*(s+2)*4^(s+1+t))*p := by
    unfold betaDenominator p
    ring
  rw [betaUnits,hn,hd,Nat.mul_div_mul_right _ _ hp]

#print axioms betaUnits_choose
end Response.SATSign.DotMoment

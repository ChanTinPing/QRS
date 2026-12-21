module

public import TrueFourCycleIndependentOffShortFirstRejectFactorialMoment
public import TrueFourCycleIndependentOffShortStoppedNumericDebts
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- One normalized bad successor has width 2(b+j)/h. Summing
its actual first-position budget k(b+k) on the same clock horizon
pays only one width; the factor exp(2(1+ζ)S) cancels the h. -/
theorem off_short_first_reject_same_clock_budget
    (h S ζ b : ℝ) (J : ℕ)
    (hh : 1≤h) (hS : 0≤S) (hζ : 0≤ζ) (hb : 0≤b)
    (hSmall : ζ*S≤1) (hClock : 2*S=Real.log (1+2*h)) :
    let x := 2*(1+ζ)*S
    (∑ k∈range J,(h⁻¹*((k:ℝ)*(b+k)))*(x^k/(k.factorial:ℝ)))≤
      3*Real.exp 2*((b+1)*x+x^2) := by
  intro x
  have h₂ : 0<h := by linarith
  have hx : 0≤x := by dsimp [x]; positivity
  simp only [mul_assoc,←Finset.mul_sum]
  have hMoment := off_short_first_reject_factorial_moment x b hx hb J
  simp only [mul_assoc] at hMoment
  refine (mul_le_mul_of_nonneg_left hMoment (inv_nonneg.mpr h₂.le)).trans ?_
  have hExp : Real.exp x≤(3*Real.exp 2)*h := by
    change Real.exp (2*(1+ζ)*S)≤_
    rw [show 2*(1+ζ)*S=2*S+2*(ζ*S) by ring,Real.exp_add,hClock,
      Real.exp_log (by linarith)]
    calc
      _ ≤ (3*h)*Real.exp 2 := mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ h⁻¹*(((3*Real.exp 2)*h)*((b+1)*x+x^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp (by positivity)) (inv_nonneg.mpr h₂.le)
    _ = (h⁻¹*h)*(3*Real.exp 2*((b+1)*x+x^2)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h₂.ne',one_mul,mul_assoc]

end
end JSP960.TrueFourCycle

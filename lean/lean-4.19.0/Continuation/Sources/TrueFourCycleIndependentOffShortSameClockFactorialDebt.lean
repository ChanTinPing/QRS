module

public import TrueFourCycleIndependentOffShortTrueClockVolumeAndStoppedFirstDebt
public import TrueFourCycleFreshShortTrunkTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

/-- The factorial debt at the same horizon as the first calibrated
debt. The cutoff remains the literal (port-dependent) earlier length. -/
theorem off_short_same_clock_factorial_debt
    (J₀ J : ℕ) (h S ζ : ℝ)
    (hh : 1≤h) (hS : 0≤S) (hζ : 0≤ζ) (hSmall : ζ*S≤1)
    (hClock : 2*S=Real.log (1+2*h)) :
    (∑ k∈(range J).filter (fun k=>J₀≤k),
      (S*(2*(1+ζ)))^k/(k.factorial:ℝ))≤
      (2:ℝ)⁻¹^J₀*(9*Real.exp 4)*h^2 := by
  let x := S*(2*(1+ζ))
  refine (off_fresh_short_trunk_tail_finite J₀ J x (by dsimp [x]; positivity)).trans ?_
  have hExp := Real.sum_le_exp_of_nonneg (show 0≤2*x by dsimp [x]; positivity) J
  calc
    _ ≤ (2:ℝ)⁻¹^J₀*Real.exp (2*x) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = (2:ℝ)⁻¹^J₀*((1+2*h)^2*Real.exp (4*(ζ*S))) := by
      rw [show 2*x=(2*S)+(2*S)+4*(ζ*S) by dsimp [x]; ring,
        Real.exp_add, Real.exp_add,hClock,Real.exp_log (by linarith)]
      ring
    _ ≤ (2:ℝ)⁻¹^J₀*((3*h)^2*Real.exp 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleIndependentOffShortTrunkLiteralReversal
public import TrueFourCycleIndependentOffFixedTotalClock
public import TrueFourCycleIndependentOffFreshClockConvolution
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

/-- Exact termwise clock gluing for one actual local split. The final
common birth is integrated once; only the unordered interleaving of
the two arms contributes the displayed binomial. -/
theorem off_short_clock_glue_one
    (h : ℝ) (hh : 0<h) (k a b : ℕ) :
    let S := degreeGateNormHorizon h
    h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1 =
      ((a+b).choose a:ℝ) *
        ∫ u in (0:ℝ)..S,offFreshDividedPower k (S-u)*offFreshDividedPower (a+b) u := by
  intro S
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  rw [off_fresh_divided_power_convolution S hS,
    off_native_fixed_total_clock_exact h hh a b (k+1)]
  have hLen : k+1+a+b=k+(a+b)+1 := by omega
  rw [hLen]
  unfold offFreshDividedPower
  ring

/-- The signed coefficient of the last common birth is negative,
separate from every earlier physical trunk letter. -/
theorem off_short_clock_glue_signed
    (h : ℝ) (hh : 0<h) (k a b : ℕ) :
    let S := degreeGateNormHorizon h
    (-1:ℝ)^(k+1+a+b)*h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1 =
      (-((-1:ℝ)^k)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)) *
        ∫ u in (0:ℝ)..S,offFreshDividedPower k (S-u)*offFreshDividedPower (a+b) u := by
  intro S
  rw [mul_assoc,off_short_clock_glue_one h hh k a b]
  rw [show k+1+a+b=k+1+(a+b) by omega,pow_add,pow_succ]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

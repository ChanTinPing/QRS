module

public import TrueFourCycleIndependentOffShortClockBetaExact
public import TrueFourCycleIndependentOffFixedTotalClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory JSP960.TrueFourCycle
open scoped Interval
noncomputable section

/-- Same local beta factor as the physical clock of the actual port.
The raw mark has one positive common birth more than k+a+b. -/
theorem off_short_actual_beta_fork_factor (h : ℝ) (hh : 0<h) (a b k : ℕ) :
    let S := degreeGateNormHorizon h
    h^k*degreeGateForkMass h a b (k+1) 1 =
      ((a+b).choose a:ℝ)*h⁻¹^(a+b+1)*
        (∫ u in (0:ℝ)..S,(S-u)^k/(k.factorial:ℝ)*(u^(a+b)/((a+b).factorial:ℝ))) := by
  intro S
  rw [off_short_clock_beta_exact]
  have hEq : k+1+a+b=k+(a+b+1) := by omega
  have hFlat := off_native_fixed_total_clock_exact h hh a b (k+1)
  rw [hEq, pow_add h] at hFlat
  have hLen : k+(a+b+1)=k+(a+b)+1 := by omega
  rw [hLen] at hFlat
  have hInv : h⁻¹^(a+b+1)*h^(a+b+1)=1 := by
    rw [←mul_pow,inv_mul_cancel₀ hh.ne',one_pow]
  calc
    _ = h⁻¹^(a+b+1)*((h^k*h^(a+b+1))*degreeGateForkMass h a b (k+1) 1) := by
      calc
        _ = 1*(h^k*degreeGateForkMass h a b (k+1) 1) := by ring
        _ = _ := by rw [←hInv]; ring
    _ = _ := by rw [hFlat]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffFixedTotalClock
public import TrueFourCycleIndependentOffShortTrueRootForkAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- Use the strict native coefficient inequality at k=0, not the
short retained kernel with k earlier calls and an extra positive fork.
The two genuine marks and their original parent omissions are in the
native roster; the clock is exact before applying the absolute bound. -/
theorem off_short_true_root_fork_clock_abs
    (N d D a b : ℕ) (G : Graph) (h : ℝ) (hh : 0<h)
    (dial : ℝ≥0∞) [Fact (dial≤1)]
    (ha : D+a+1≤d) (hb : D+b+1≤d)
    (hCal : DegreeGatePhysicalRowCal N D G dial h 2)
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGateNativeMarkedSector N d a b 0 G) :
    |degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z|≤
      2*2^(1+2*(a+b))*degreeGateModelQ h 1*
        (h⁻¹^(a+b)*(((a+b).choose a:ℝ)*degreeGateNormHorizon h^(a+b)/((a+b).factorial:ℝ))) := by
  have hNative := degree_gate_native_sector_coefficient_bound N d D a b 0 G 1 h 2 dial
    (by simp) hh (by norm_num) ha hb hCal z hz
  simp only [Nat.sub_zero] at hNative
  have hNormalized := off_native_fixed_total_clock_exact h hh a b 0
  simp only [Nat.zero_add] at hNormalized
  have hMass : degreeGateForkMass h a b 0 1 =
      h⁻¹^(a+b)*(((a+b).choose a:ℝ)*degreeGateNormHorizon h^(a+b)/((a+b).factorial:ℝ)) := by
    rw [←hNormalized,←mul_assoc,←mul_pow,inv_mul_cancel₀ hh.ne',one_pow,one_mul]
  refine hNative.trans_eq ?_
  rw [hMass]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

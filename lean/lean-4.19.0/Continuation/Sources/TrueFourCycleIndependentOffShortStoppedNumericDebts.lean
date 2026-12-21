module

public import TrueFourCycleIndependentOffShortStoppedThreeDebts
@[expose] public section
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- Calibration pays the positive trunk volume h, rejection costs one
normalized width, and cutoff uses the doubled factorial majorant. -/
theorem off_short_stopped_numeric_three_debts
    (N i J : ℕ) (good : ℕ→Graph→Prop)
    (actual compatible relaxed infinite finite : Graph→Edge→ℝ)
    (C h η : ℝ)
    (h₁ : guardedHostMean (physicalCompleteOffers N) good (fun G=> ∑ e∈G.toFinset, |actual G e-compatible G e|) i 0 (physicalCompleteGraph N)≤C*(h*η))
    (h₂ : guardedHostMean (physicalCompleteOffers N) good (fun G=> ∑ e∈G.toFinset, |compatible G e-relaxed G e|) i 0 (physicalCompleteGraph N)≤C)
    (h₃ : guardedHostMean (physicalCompleteOffers N) good (fun G=> ∑ e∈G.toFinset, |infinite G e-finite G e|) i 0 (physicalCompleteGraph N)≤C*((2:ℝ)⁻¹^J*h^2)) :
    guardedHostMean (physicalCompleteOffers N) good (fun G=> ∑ e∈G.toFinset, |(actual G e-compatible G e)+(compatible G e-relaxed G e)+(infinite G e-finite G e)|) i 0 (physicalCompleteGraph N)≤
      C*(h*η+1+(2:ℝ)⁻¹^J*h^2) := by
  exact (off_short_stopped_three_root_debts N i good actual compatible relaxed infinite finite
    _ _ _ h₁ h₂ h₃).trans_eq (by ring)

end
end JSP960.TrueFourCycle

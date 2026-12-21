module

public import TrueFourCycleIndependentOffShortIntegratedAcceptedTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_coefficient_dial_continuous
    (N d : ℕ) (G : Graph) (s : ℝ) (z : DegreeGateHostMarkedObject) :
    Continuous (fun b=>degreeGateNativeMarkedCoefficient N d G s b z) := by
  unfold degreeGateNativeMarkedCoefficient
  dsimp only
  split
  · split
    · exact continuous_iff_continuousAt.mpr
        (fun b=>(degree_gate_mean_hasDerivAt _ _ _ b).continuousAt)
    · exact continuous_const
  · exact continuous_const

/-- Multiplying an admitted signed finite marked sum by its
pre-state gradient and dividing by the true live count still
gives a continuous dial map (including zero-count states). -/
theorem off_native_retained_signed_dial_continuous
    (N d : ℕ) (G : Graph) (A : Finset DegreeGateHostMarkedObject)
    (grad : Edge→ℝ) (s : ℝ) :
    Continuous (fun b=>(∑ z∈A,grad z.1*degreeGateNativeMarkedCoefficient N d G s b z) /
      ((liveProposals (physicalCompleteOffers N) G).card:ℝ)) := by
  apply Continuous.div_const
  exact continuous_finset_sum _ (fun z _=>continuous_const.mul
    (off_native_coefficient_dial_continuous N d G s z))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

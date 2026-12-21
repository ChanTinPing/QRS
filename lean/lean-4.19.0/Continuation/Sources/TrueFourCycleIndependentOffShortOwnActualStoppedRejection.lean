module

public import TrueFourCycleIndependentOffShortActualLocalPortProjection
@[expose] public section
namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_own_actual_stopped_rejection
    (N i d M J a b : ℕ) (good : ℕ→Graph→Prop)
    (hWheel : ∀ G,good i G → offDeepWheelGood N i G)
    (h q U : ℝ) (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i)
    (hq : 0≤q)
    (hCap : ∀ G,good i G→∀ p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G,
      (offShortActualLocalStart N d a b G p).2.card+J≤M)
    (hh : 1≤h) (hδ : (N:ℝ)^(-offDeepA)≤1)
    (hSmall : 2*(N:ℝ)^(-offDeepA)*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hWidth : guardedHostMean (physicalCompleteOffers N) good
      (fun G=>h⁻¹^(1+a+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤U) :
    guardedHostMean (physicalCompleteOffers N) good (fun G=>
      ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach,
        q*(∑ k∈range (J+1),((offShortActualLocalRejectedWords N d a b G p k).card:ℝ)*
          degreeGateForkMass h a b (k+1) 1))
      i 0 (physicalCompleteGraph N) ≤
        (q*((a+b).choose a:ℝ)*(degreeGateNormHorizon h)^(1+a+b)*
          ((12*Real.exp 1)*(M:ℝ)*degreeGateNormHorizon h))*U := by
  refine off_short_actual_stopped_rejected_ports N i d M J a b good hWheel h q U hEq hq
    (fun G=>degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (offShortActualLocalStart N d a b) (offShortActualLocalRejectedWords N d a b)
    (fun _ _=>Finset.Subset.rfl) hCap ?_ hh hδ hSmall hClock hWidth
  intro G _p p k _hk W hW
  exact (Finset.mem_filter.mp hW).2

end
end JSP960.TrueFourCycle
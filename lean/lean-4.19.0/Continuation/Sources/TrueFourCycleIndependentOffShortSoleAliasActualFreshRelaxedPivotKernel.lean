module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshCompleteRowRead
public import TrueFourCycleIndependentOffShortFinitePortNegativeKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

/-- Literal unrestricted restored fresh component at one real
pivot. The local field contains h once, and the sign and pair
fork time are propagated on the counted true backward words. -/
theorem off_short_actual_fresh_relaxed_pivot_kernel
    (N d L a b J : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (f e : CutEdge G) (h : ℝ) (hh : 0<h) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let S := degreeGateNormHorizon h
    let C := physicalTransition G T hw h
    let A := offShortFreshActualPortsAtPivot N d L a b G base shared f
    (A.card:ℝ)*(∑ k∈range J,
      h*offShortDecoratedTrunkNumerator G T hw (Pi.single f 1) k e*
        (-1:ℝ)^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1) =
    -((A.card:ℝ)*(∑ k∈range J,∫ u in (0:ℝ)..S,
      ((C^k) (Pi.single f 1) e)*((-1:ℝ)^k*offFreshDividedPower k (S-u))*
      (h*h⁻¹^(1+a+b)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)*
        offFreshDividedPower (a+b) u))) := by
  intro T hw S C A
  have hClock := off_short_finite_port_negative_kernel A (fun _=>a) (fun _=>b) (fun _=>h)
    G T hw (fun _=>f) e J h hh
  dsimp only at hClock
  simpa only [Finset.sum_const,nsmul_eq_mul,C,S,T,hw] using hClock

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

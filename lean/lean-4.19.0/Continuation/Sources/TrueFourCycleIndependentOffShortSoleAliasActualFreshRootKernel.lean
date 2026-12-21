module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshNameDebtStopped
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRelaxedPivotKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

/-- Same physical pivot and same raw fork weight; only the compatibility
filter and the retained depth interval have been relaxed. -/
def offShortFreshActualRelaxedRoot
    (N d L a b J : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (h : ℝ) (e : CutEdge G) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  degreeGateModelQ h 1 * ∑ f : CutEdge G,
    ((offShortFreshActualPortsAtPivot N d L a b G base shared f).card:ℝ) *
      (∑ k∈range J,
        h*offShortDecoratedTrunkNumerator G T hw (Pi.single f 1) k e*
          (-1:ℝ)^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1)

theorem off_short_actual_fresh_relaxed_root_kernel
    (N d L a b J : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (h : ℝ) (hh : 0<h) (e : CutEdge G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let S := degreeGateNormHorizon h
    let C := physicalTransition G T hw h
    offShortFreshActualRelaxedRoot N d L a b J G base shared h e =
      -(degreeGateModelQ h 1 * ∑ f : CutEdge G,
        ((offShortFreshActualPortsAtPivot N d L a b G base shared f).card:ℝ) *
          (∑ k∈range J,∫ u in (0:ℝ)..S,
            ((C^k) (Pi.single f 1) e)*((-1:ℝ)^k*offFreshDividedPower k (S-u))*
            (h*h⁻¹^(1+a+b)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)*
              offFreshDividedPower (a+b) u))) := by
  intro T hw S C
  unfold offShortFreshActualRelaxedRoot
  dsimp only
  rw [←mul_neg, ←Finset.sum_neg_distrib]
  apply congrArg (fun r : ℝ=>degreeGateModelQ h 1*r)
  apply Finset.sum_congr rfl
  intro f _
  exact off_short_actual_fresh_relaxed_pivot_kernel N d L a b J G base shared f e h hh

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

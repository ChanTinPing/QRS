module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRestoredReadout
public import TrueFourCycleIndependentOffShortActualRejectedPortForkDebt
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- For fixed e,f and the literal ordered local port, forgetting the
initial label set changes no *unrestricted* backward-word count. -/
theorem off_short_fresh_actual_relaxed_root_words
    (N d L a b J : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (h : ℝ) (hh : 0<h) (e : CutEdge G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    offShortFreshActualRelaxedRoot N d L a b J G base shared h e =
      ∑ f : CutEdge G,∑ p∈offShortFreshActualPortsAtPivot N d L a b G base shared f,
        let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
        ∑ k∈range J,((offShortTrueBackToRoot hw e k s).card:ℝ)*
          (h*((-1:ℝ)^(k+1+a+b)*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1))) := by
  intro T hw
  unfold offShortFreshActualRelaxedRoot
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let P := offShortFreshActualPortsAtPivot N d L a b G base shared f
  let A := fun k=>h*offShortDecoratedTrunkNumerator G T hw (Pi.single f 1) k e*
          (-1:ℝ)^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1
  change degreeGateModelQ h 1*((P.card:ℝ)*∑ k∈range J,A k)=_
  rw [←nsmul_eq_mul,←Finset.sum_const,Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
  have hCount := off_short_true_back_to_root_card_at_original_root hw h e s k
  have hNum : offShortDecoratedTrunkNumerator G T hw (Pi.single f 1) k e =
      ((offShortTrueBackToRoot hw e k s).card:ℝ) := by
    have hP := off_short_decorated_trunk_fixed_pivot G T hw h k e f
    change h⁻¹^k*offShortDecoratedTrunkNumerator G T hw (Pi.single f 1) k e =
      ((physicalTransition G T hw h)^k) (Pi.single f 1) e at hP
    have hc : h⁻¹^k*((offShortTrueBackToRoot hw e k s).card:ℝ) =
      ((physicalTransition G T hw h)^k) (Pi.single f 1) e := hCount
    exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hh.ne')) (hP.trans hc.symm)
  unfold A
  rw [hNum]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

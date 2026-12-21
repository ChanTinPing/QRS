module

public import TrueFourCycleIndependentOffShortActualBackCardAtOriginalRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offShortActualPortWordsAtRoot
    (N d a b J : ℕ) (G : Graph) (e : CutEdge G)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
  let s := offShortActualLocalStart N d a b G p
  (range (J+1)).biUnion (fun k=>offShortTrueBackToRoot hw e k s)

def offShortActualPortLeadingWeight {G : Graph} {T : Finset Offer}
    (h : ℝ) (a b : ℕ) (W : List (OffFreshBackwardMove G T)) : ℝ :=
  (-1:ℝ)^(W.length+1+a+b)*degreeGateModelQ h 1*
    degreeGateForkMass h a b (W.length+1) 1

/-- Absolute cost of the three disjoint removals, after summing all
actual native local ports at the same original root. -/
theorem off_short_actual_all_ports_relaxation
    (N d B J a b : ℕ) (G : Graph) (e : CutEdge G) (h : ℝ)
    (hh : 0<h) (hq : 0≤degreeGateModelQ h 1) :
    let P := (degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
      (fun p=>p.val∈offShortCleanLocalPorts N d a b G)
    let A := offShortActualPortWordsAtRoot N d a b J G e
    let s := offShortActualLocalStart N d a b G
    let w := offShortActualPortLeadingWeight (G:=G)
      (T:=liveProposals (physicalCompleteOffers N) G) h a b
    let m (W : List (OffFreshBackwardMove G (liveProposals (physicalCompleteOffers N) G))) :=
      degreeGateModelQ h 1*degreeGateForkMass h a b (W.length+1) 1
    |(∑ p∈P,∑ W∈(A p).filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
         ∀ i,¬offFreshActualBadLabelAt (s p) W i),w W) -
      (∑ p∈P,∑ W∈A p,w W)| ≤
    ∑ p∈P, ((∑ W∈(A p).filter (fun W=>W.length<B),m W)+
      (∑ W∈(A p).filter (fun W=>B≤W.length ∧ J<W.length+1+a+b),m W)+
      (∑ W∈(A p).filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ¬∀ i,¬offFreshActualBadLabelAt (s p) W i),m W)) := by
  intro P A s w m
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro p _
  exact off_short_actual_relaxation_debt_bound (s p) (A p) B J a b h
    (degreeGateModelQ h 1) hh hq

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
module

public import TrueFourCycleIndependentOffShortActualCompatibleSigmaEquiv
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section
def offShortActualNativeToCleanWordBank
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (ha : a≤L) (hb : b≤L) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    {z // z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort} ≃
    (Σ p : {p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G //
      p.val∈offShortCleanLocalPorts N d a b G ∧ p.val.2.2=τ},
      {W // W∈(offShortTrueBackToRoot hw e k (offShortActualLocalStart N d a b G p.val)).filter
        (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
          ∀ i,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p.val) W i)}) := by
  intro T hw
  exact (offShortActualCompatibleSigmaEquiv N d k B L J a b G base τ e hSort hComplete
    hB hJ hD ha hb).symm.trans
      (Equiv.sigmaCongrRight (fun p=>offShortCompatibleBackFibreEquiv hw
        (offShortActualLocalStart N d a b G p.val) e B J a b k hB hJ))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
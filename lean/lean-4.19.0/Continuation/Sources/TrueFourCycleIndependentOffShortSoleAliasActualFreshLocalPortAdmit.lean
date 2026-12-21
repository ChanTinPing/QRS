module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRootRowsExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A compatible rerooted pair can be entered into the exact local
unmarked roster using the very same true fresh third as a witness.
The terminal common seed σ is still present at address 0. -/
theorem off_short_fresh_actual_local_unmarked_mem
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (f : CutEdge G) (W V : DegreeGateWord) (x y : ℕ) (τ : Offer)
    (hComplete : f.val∈(physicalCompleteGraph N).toFinset)
    (hW : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) f.val none W)
    (hV : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) f.val none V)
    (hLenW : W.length=1+a) (hLenV : V.length=1+b)
    (hNe : W≠V) (hCut : ∀ i,DegreeGateSharedIndex W V i↔i<1)
    (hEndW : degreeGateWordEnd f.val W=canonicalEdge x y)
    (hEndV : degreeGateWordEnd f.val V=canonicalEdge x y)
    (hOne : (offNativePairFootprint f.val W V).card+1=3+a+b)
    (hA : a≤L) (hB : b≤L) (hJ : 1+a+b≤offShortReleaseCutoff L N)
    (hd : offShortReleaseCutoff L N<d)
    (hBit : decide ((W[0]?).map Prod.snd=(V[0]?).map Prod.snd)=shared)
    (hLive : τ∈offFreshIncidentOffers (liveProposals (physicalCompleteOffers N) G) x y)
    (hNew : degreeGateThird (canonicalEdge x y) τ∉offNativePairFootprint f.val W V) :
    (f.val,(W,V))∈offShortFreshActualUnmarkedPorts N d L a b G base shared := by
  have hf : f.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
    Finset.mem_filter.mpr ⟨hComplete,List.mem_toFinset.mp f.property⟩
  have hSub := off_short_actual_complete_fresh_row_subset N d 0 a b L 0 G base shared f.val W V x y
    hf (by simpa using hLenW) (by simpa using hLenV) hNe (by simpa using hCut)
    hW hV hEndW hEndV (by simpa using hOne) (by omega) hA hB (by omega) hd hBit
  have hRow : (f.val,(W,V),τ)∈offShortActualCompleteFreshTipRow
      (liveProposals (physicalCompleteOffers N) G) f.val W V x y :=
    Finset.mem_map.mpr ⟨τ,Finset.mem_filter.mpr ⟨hLive,hNew⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨(f.val,(W,V),τ),hSub hRow,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

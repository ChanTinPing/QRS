module

public import TrueFourCycleIndependentOffShortActualStoppedCalibratedPorts
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Every real re-rooted port carries its genuine pivot, even if the
set of such ports is empty on a different host. -/
def offShortActualLocalPivot (N d a b : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) : CutEdge G := by
  refine ⟨p.val.1,?_⟩
  obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp p.property
  obtain ⟨_,_,hp⟩ := Finset.mem_image.mp hp
  change p.val.1∈G.toFinset
  rw [←congrArg Prod.fst hp]
  exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2

def offShortActualLocalStart (N d a b : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) : OffFreshBackwardState G :=
  (offShortActualLocalPivot N d a b G p,
   offNativePairFootprint p.val.1 p.val.2.1.1 p.val.2.1.2)

/-- The maximal legitimate rejected roster is built from the
positive virtual-tag words but filtered by actual legality and an
actual earlier bad coordinate. This is not a synthetic walk on a
host resampled independently of the port. -/
def offShortActualLocalRejectedWords (N d a b : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) (k : ℕ) :
    Finset (List (OffFreshBackwardMove G (liveProposals (physicalCompleteOffers N) G))) :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
  let s := offShortActualLocalStart N d a b G p
  let F := offFreshShortBackwardOrdinary G T hw
  (offFreshBackwardTaggedWords F F offFreshShortBackwardEnroll k k s).filter (fun W=>
    W.length=k ∧ offFreshActualBackwardLegal hw s W ∧ ∃ j<k,offFreshActualBadLabelAt s W j)

theorem off_short_actual_local_rejected_words_spec (N d a b : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (W : List (OffFreshBackwardMove G (liveProposals (physicalCompleteOffers N) G))) (k : ℕ)
    (hk : W.length=k)
    (hW : offFreshActualBackwardLegal (fun _ h=>(mem_filter.mp h).2)
      (offShortActualLocalStart N d a b G p) W)
    (hBad : ∃ j<k,offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p) W j) :
    W∈offShortActualLocalRejectedWords N d a b G p k := by
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
  let s := offShortActualLocalStart N d a b G p
  let F := offFreshShortBackwardOrdinary G T hw
  have hAccept (L : List (OffFreshBackwardMove G T)) :
      ∀ x, offFreshActualBackwardLegal hw x L →
        offFreshBackwardWordAccept F F offFreshShortBackwardEnroll L L.length x := by
    induction L with
    | nil => intro x _; trivial
    | cons b L ih =>
      intro x h
      exact ⟨off_fresh_short_backward_native_move_mem hw x b h.1 h.2.1 h.2.2.1,
        ih _ h.2.2.2⟩
  have hVirt := hAccept W s hW
  have hm := off_fresh_backward_actual_word_mem F F offFreshShortBackwardEnroll W W.length s hVirt
  rw [hk] at hm
  exact Finset.mem_filter.mpr ⟨hm,hk,hW,hBad⟩

end
end JSP960.TrueFourCycle

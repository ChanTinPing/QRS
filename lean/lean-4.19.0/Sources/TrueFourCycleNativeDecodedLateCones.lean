module

public import TrueFourCycleNativeUnbranchedWords
public import TrueFourCycleNativeScopedConeFresh
@[expose] public section

/-! Every fresh marked arrival below a decoded private word's
first unread prefix lies in a cone disjoint from all actual old
reads. Both its pin and the caller of its next paid row inherit
the same first unread prefix. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R K Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def firstUnreadWordCones (W : K→HostEdge g×List (OfferType os)) (cut : K→ℕ) :
    Set (HostEdge g×List (OfferType os)) :=
  {q | ∃ i,cut i<(W i).2.length ∧ q=wordStem W i (cut i+1)}

theorem first_unread_word_cones_nonempty_words (W : K→HostEdge g×List (OfferType os)) (cut : K→ℕ) :
    ∀ e w,(e,w)∈firstUnreadWordCones W cut→w≠[] := by
  intro e w h hNone
  obtain ⟨i,hI,hEq⟩ := h
  have hW : w=(W i).2.take (cut i+1) := by
    change (e,w)=((W i).1,(W i).2.take (cut i+1)) at hEq
    exact (Prod.mk.inj hEq).2
  have hL := congrArg List.length (hNone.symm.trans hW)
  simp only [List.length_nil,List.length_take,min_eq_left (Nat.succ_le_of_lt hI)] at hL
  omega

theorem fixed_tagged_arrival_below_first_unread
    (W : K→HostEdge g×List (OfferType os)) (cut : K→ℕ) (i : K) (j : ℕ)
    (hI : cut i < j) (hJ : j≤(W i).2.length)
    (a : Address (HostEdge g) g os B)
    (hTag : a.1.root=(W i).1) (hWord : word a=(W i).2.take j)
    (hCap : a.1.history.back.length<B) :
    let w := (W i).2.take (cut i+1)
    (a.1.root,w)∈firstUnreadWordCones W cut ∧ w<+:word a ∧
    ((nextCall a).root,w)∈firstUnreadWordCones W cut ∧ w<+:callStem (nextCall a) := by
  intro w
  have hL : cut i+1≤j := by omega
  have hP : w<+:(W i).2.take j := by
    simpa only [w,List.take_take,min_eq_left hL] using List.take_prefix (cut i+1) ((W i).2.take j)
  have hIn : (a.1.root,w)∈firstUnreadWordCones W cut :=
    ⟨i,hI.trans_le hJ,Prod.ext hTag rfl⟩
  have hQ : callStem (nextCall a)=word a := callStem_nextCall a.1 a rfl hCap
  exact ⟨hIn,hWord.symm ▸ hP,hIn,hQ.symm ▸ (hWord.symm ▸ hP)⟩

theorem all_named_unread_entrances_preserve_actual_old_scope [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call R g os B) Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hAll : within seen g.toFinset=seed)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (W : K→HostEdge g×List (OfferType (trimOffers os ban))) (cut : K→ℕ) :
    let P := actualPresentation R g os B hinit
    let U := scopedTimedHistory seed ban D Js
    let G := U.stopAtMarkerGuard (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
    (∀ i,cut i<(W i).2.length→
      ¬OldPrivateReadWord seed ban (W i).1 (G.run x).1 ((W i).2.take (cut i+1))) →
    ∀ q∈(G.readProgram.run x).1,q∈outsideSelectedPrivateCones ban (firstUnreadWordCones W cut) := by
  intro P U G hNo
  apply actual_stopped_geometry_admits_deep_private_cones hinit seed seen ban D Js hRoot hWord hCap hAll
    x (firstUnreadWordCones W cut) (first_unread_word_cones_nonempty_words W cut)
  intro e w hw
  obtain ⟨i,hi,heq⟩ := hw
  change (e,w)=((W i).1,(W i).2.take (cut i+1)) at heq
  obtain ⟨he,hw'⟩ := Prod.mk.inj heq
  rw [he,hw']
  exact hNo i hi

end
end JSP960.TrueFourCycle


module

public import TrueFourCycleForwardNativeClocks
@[expose] public section

/-! A fixed named paid call really succeeds in an accepting world of
the original flagged chronology. No independent private clock is
introduced in this step. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1300000 in
theorem native_active_forward_paid_scan
    {Root : Type*} {g : Graph} {os : List Offer} {d B : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ) (hr : Function.Injective r)
    (k : ℕ)
    (hRaw : ∀ right : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r right) k)
    (T : OfferType os) (hAway : T.val≠(label i).val)
    (c : Call Root g os B) (pivot : Edge)
    (he : pivot∈faceEdges T.val)
    (hF : (physicalCall c).focus=faceEdges T.val\{pivot})
    (hParent : (physicalCall c).parent=some T.val)
    (hActive : ∃ j∈activeTaggedDeleteTrace
      (trueFlaggedMark (fun j => (label j).val) i) (g.toFinset,g.toFinset) (twoClockOrder i (nativeForwardClock label r)),
      (label j.1).val=T.val) :
    ∃ right : Bool,(timed (twoRawForwardGetter (label i).val r right) catalog nextCall k c (r (T,false))).2=true := by
  classical
  let lab := fun j => (label j).val
  let x := nativeForwardClock label r
  let H := g.toFinset
  let mark := trueFlaggedMark lab i
  let P := actualPresentation Root g os B hinit
  obtain ⟨q,hq,hKey⟩ := hActive
  have hK : label q.1=T := Subtype.ext hKey
  have hMem := (activeTaggedDeleteTrace_sublist mark (H,H) (twoClockOrder i x)).subset hq
  have hRost : q∈twoClockRoster i := (List.mergeSort_perm _ _).mem_iff.mp hMem
  have hN : q.1≠i := fun heq => hAway (hKey.symm.trans (congrArg lab heq))
  have hSame : leftPriorityFlag q=rightPriorityFlag i q :=
    not_ne_iff.mp (fun h => hN ((twoClock_flags_disagree_exact i q hRost).mp h))
  have hFalse := (true_twoClockOrder_same_flags_false_copy i x q hMem hSame).1
  have hx : x q=r (T,false) := by change r (label q.1,q.2)=_; rw [hK,hFalse]
  obtain ⟨a,b,hSplit,hAct⟩ := activeTaggedDeleteTrace_split mark (H,H) (twoClockOrder i x) q hq
  obtain ⟨hOL,hOR,hSL,hSR⟩ := nativeForward_sorted_phases label ho i r hr
  let pL := nativeForwardPriority label i r false
  let pR := nativeForwardPriority label i r true
  have hLClock : pL (lab q.1)=x q := by
    change nativeForwardPriority label i r false (label q.1).val=x q
    rw [hx,nativeForwardPriority_key,hK]
    rfl
  have hRClock : pR (lab q.1)=x q := by
    change nativeForwardPriority label i r true (label q.1).val=x q
    rw [hx,nativeForwardPriority_key,hK]
    simp [hN]
  have hExL := genuine_rawReach_excluded_by_offer_cap P pL k c (x q) (hRaw false)
  have hExR := genuine_rawReach_excluded_by_offer_cap P pR k c (x q) (hRaw true)
  have hLab : lab q.1=T.val := hKey
  have h := shared_active_mark_timed_pair_at_chosen_edge P hg lab i x
    (nativeForwardClock_injective label r hr) a b q hSplit hSame pL pR hOL hOR hSL hSR hLClock hRClock
    k pivot (by rwa [hLab]) c (by rw [hLab]; exact hF) (by rw [hLab]; exact hParent) hExL hExR hAct
  have hG' (right : Bool) (p : Offer→ℝ) (heq : p=nativeForwardPriority label i r right)
      (hYes : (timed (p ∘ P.kind) P.catalog P.next k c (x q)).2=true) :
      (timed (twoRawForwardGetter (label i).val r right) catalog nextCall k c (r (T,false))).2=true := by
    rw [nativeForwardGetter_priority label i r right,←heq,←hx]
    exact hYes
  let G := (a.map mark).foldl commonDeleteStep (H,H)
  cases hLeft : acceptLeft G.1 (mark q) with
  | false =>
    have hRight : acceptRight G.2 (mark q)=true := by
      apply Bool.eq_true_of_not_eq_false
      exact fun hn => hAct (hLeft.trans hn.symm)
    exact ⟨true,hG' true pR rfl (h.2 hRight)⟩
  | true =>
    exact ⟨false,hG' false pL rfl (h.1 hLeft)⟩

end
end JSP960.TrueFourCycle

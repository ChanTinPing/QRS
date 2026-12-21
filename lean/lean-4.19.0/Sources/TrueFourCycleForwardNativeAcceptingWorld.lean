module

public import TrueFourCycleForwardNativePaidScan
@[expose] public section

/-! Choose the genuinely accepting replica, not merely a replica
in which the two nonpivot auxiliary resources survive. The latter
need not be the accepting replica when the third resource died. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem sorted_strict_prefix_at_letter {I : Type*} (x : I→ℝ)
    (a b : List I) (q : I) (h : (a++q::b).Pairwise (fun u v => x u<x v)) :
    (a++q::b).filter (fun u => decide (x u<x q))=a := by
  have hL (u : I) (hu : u∈a) : x u<x q :=
    (List.pairwise_append.mp h).2.2 u hu q List.mem_cons_self
  have hR (u : I) (hu : u∈q::b) : ¬x u<x q := by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact lt_irrefl _
    · exact not_lt_of_gt ((List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 u hu)
  rw [List.filter_append,List.filter_eq_self.mpr (fun u hu => decide_eq_true (hL u hu)),
    List.filter_eq_nil_iff.mpr (fun u hu hD => hR u hu (of_decide_eq_true hD)),List.append_nil]

def nativeActualAcceptWorld {os : List Offer} {d : ℕ}
    (g : Graph) (label : Fin d ≃ OfferType os) (i : Fin d)
    (r : OfferType os×Bool→ℝ) (T : OfferType os) : Bool :=
  let x := nativeForwardClock label r
  let q := (label.symm T,false)
  let mark := trueFlaggedMark (fun j => (label j).val) i
  let pre := (twoClockOrder i x).filter (fun z => decide (x z<x q))
  !(acceptLeft ((pre.map mark).foldl commonDeleteStep (g.toFinset,g.toFinset)).1 (mark q))

set_option maxHeartbeats 1300000 in
theorem native_active_forward_genuine_accepting_scan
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
    (timed (twoRawForwardGetter (label i).val r (nativeActualAcceptWorld g label i r T))
      catalog nextCall k c (r (T,false))).2=true := by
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
  have hQ : q=(label.symm T,false) := Prod.ext
    (label.injective (hK.trans (label.apply_symm_apply T).symm)) hFalse
  have hW : nativeActualAcceptWorld g label i r T= !(acceptLeft G.1 (mark q)) := by
    have hSorted := true_twoClockOrder_strict i x (nativeForwardClock_injective label r hr)
    rw [hSplit] at hSorted
    let pre := (twoClockOrder i x).filter (fun z => decide (x z<x (label.symm T,false)))
    have hPre : pre=a := by
      dsimp only [pre]
      rw [←hQ,hSplit,sorted_strict_prefix_at_letter x a b q hSorted]
    change (!(acceptLeft ((pre.map mark).foldl commonDeleteStep (H,H)).1 (mark (label.symm T,false)))) = _
    rw [hPre,←hQ]
  rw [hW]
  cases hLeft : acceptLeft G.1 (mark q) with
  | false =>
    have hRight : acceptRight G.2 (mark q)=true := by
      apply Bool.eq_true_of_not_eq_false
      exact fun hn => hAct (hLeft.trans hn.symm)
    exact hG' true pR rfl (h.2 hRight)
  | true =>
    exact hG' false pL rfl (h.1 hLeft)

end
end JSP960.TrueFourCycle

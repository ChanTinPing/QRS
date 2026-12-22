module

public import TrueFourCycleInvokedChildAcceptance
public import TrueFourCycleForwardNativeAcceptingWorld
@[expose] public section

/-! Match a real physical common mark's acceptance in the two
chronological priority orders to its unique occurrence on the shared
raw tape. Nonpivot copies are never counted twice. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
noncomputable section

theorem active_tagged_of_exact_split
    {I E : Type*} [DecidableEq E] (f : I→SharedDeleteMark E)
    (G : Finset E×Finset E) (pre post : List I) (q : I)
    (h : let B := (pre.map f).foldl commonDeleteStep G;
      acceptLeft B.1 (f q)≠acceptRight B.2 (f q)) :
    q∈activeTaggedDeleteTrace f G (pre++q::post) := by
  induction pre generalizing G with
  | nil =>
    change acceptLeft G.1 (f q)≠acceptRight G.2 (f q) at h
    simp [activeTaggedDeleteTrace,h]
  | cons a pre ih =>
    have hNext := ih (commonDeleteStep G (f a)) h
    by_cases hA : acceptLeft G.1 (f a)≠acceptRight G.2 (f a)
    · simpa only [List.cons_append,activeTaggedDeleteTrace,ite_eq_left hA] using
        (List.mem_cons_of_mem a hNext)
    · simpa only [List.cons_append,activeTaggedDeleteTrace,ite_eq_right hA] using hNext

set_option maxHeartbeats 1250000 in
theorem native_actual_mark_acceptance_matches_raw
    {g : Graph} {os : List Offer} {d : ℕ}
    (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (pivot : Fin d)
    (r : OfferType os×Bool→ℝ) (hr : Function.Injective r)
    (T : OfferType os) (hT : T.val≠(label pivot).val) :
    let lab := fun j => (label j).val
    let x := nativeForwardClock label r
    let L := c4PhaseOrder lab (hybrid x d)
    let R := c4PhaseOrder lab (hybrid (pointSwap pivot x) d)
    let mark := trueFlaggedMark lab pivot
    let q := (label.symm T,false)
    ∃ a b, twoClockOrder pivot x=a++q::b ∧
      let G := (a.map mark).foldl commonDeleteStep (g.toFinset,g.toFinset)
      ((acceptLeft G.1 (mark q)=true ↔ accepted g L T.val) ∧
      (acceptRight G.2 (mark q)=true ↔ accepted g R T.val) ∧
      nativeActualAcceptWorld g label pivot r T=(!(acceptLeft G.1 (mark q)))) := by
  classical
  intro lab x L R mark q
  have hx := nativeForwardClock_injective label r hr
  have hq : q∈twoClockOrder pivot x := (List.mergeSort_perm _ _).mem_iff.mpr
    ((mem_twoClockRoster pivot q).mpr (Or.inl rfl))
  obtain ⟨a,b,hSplit⟩ := List.append_of_mem hq
  have hName : lab q.1=T.val := congrArg Subtype.val (label.apply_symm_apply T)
  have hAway : q.1≠pivot := fun h => hT (hName.symm.trans (congrArg lab h))
  have hl : leftPriorityFlag q=true := rfl
  have hR : rightPriorityFlag pivot q=true := by simp [q,rightPriorityFlag,hAway]
  let LL := (a.filter leftPriorityFlag).map (fun q => lab q.1)
  let LR := (a.filter (rightPriorityFlag pivot)).map (fun q => lab q.1)
  obtain ⟨_,_,hSL,hSR⟩ := nativeForward_sorted_phases label ho pivot r hr
  let pL := nativeForwardPriority label pivot r false
  let pR := nativeForwardPriority label pivot r true
  have hPL : L=LL++T.val::((b.filter leftPriorityFlag).map (fun q => lab q.1)) := by
    change c4PhaseOrder lab (hybrid x d)=_
    rw [←actual_sorted_left_is_shared_schedule pivot x hx lab,hSplit]
    simp [LL,hl,hName]
  have hPR : R=LR++T.val::((b.filter (rightPriorityFlag pivot)).map (fun q => lab q.1)) := by
    change c4PhaseOrder lab (hybrid (pointSwap pivot x) d)=_
    rw [←actual_sorted_right_is_shared_schedule pivot x hx lab,hSplit]
    simp [LR,hR,hName]
  have hPriorL : ChronologicalScan.prior pL (pL T.val) L=LL := by
    have hs : L.Pairwise (fun U V => pL U<pL V) := hSL
    rw [hPL] at hs
    rw [hPL,strict_before_named_mark _ _ _ _ hs]
  have hPriorR : ChronologicalScan.prior pR (pR T.val) R=LR := by
    have hs : R.Pairwise (fun U V => pR U<pR V) := hSR
    rw [hPR] at hs
    rw [hPR,strict_before_named_mark _ _ _ _ hs]
  let G := (a.map mark).foldl commonDeleteStep (g.toFinset,g.toFinset)
  have hG : G=((scan g LL).1.toFinset,(scan g LR).1.toFinset) :=
    shared_clock_prefix_graphs g hg lab pivot a
  have hLeft : T.val∈L := by rw [hPL]; exact List.mem_append_right _ List.mem_cons_self
  have hRight : T.val∈R := by rw [hPR]; exact List.mem_append_right _ List.mem_cons_self
  refine ⟨a,b,hSplit,?_,?_,?_⟩
  · change (acceptLeft G.1 (mark q)=true ↔ accepted g L T.val)
    rw [accepted_iff_before pL g L hSL hLeft,hPriorL,hG]
    have hF : (mark q).faces=faceEdges T.val := by change faceEdges (lab q.1)=_; rw [hName]
    unfold acceptLeft
    change ((leftPriorityFlag q && decide ((mark q).faces ⊆ (scan g LL).1.toFinset))=true ↔
      Eligible (scan g LL).1 T.val)
    rw [hl,hF,eligible_iff_edges]
    simp [Finset.subset_iff,mem_faceEdges]
  · change (acceptRight G.2 (mark q)=true ↔ accepted g R T.val)
    rw [accepted_iff_before pR g R hSR hRight,hPriorR,hG]
    have hF : (mark q).faces=faceEdges T.val := by change faceEdges (lab q.1)=_; rw [hName]
    unfold acceptRight
    change ((rightPriorityFlag pivot q && decide ((mark q).faces ⊆ (scan g LR).1.toFinset))=true ↔
      Eligible (scan g LR).1 T.val)
    rw [hR,hF,eligible_iff_edges]
    simp [Finset.subset_iff,mem_faceEdges]
  · have hSorted := true_twoClockOrder_strict pivot x hx
    rw [hSplit] at hSorted
    have hPre := sorted_strict_prefix_at_letter x a b q hSorted
    unfold nativeActualAcceptWorld
    change (!(acceptLeft (((twoClockOrder pivot x).filter (fun z => decide (x z<x q))).map mark |>.foldl
      commonDeleteStep (g.toFinset,g.toFinset)).1 (mark q)))=_
    rw [hSplit,hPre]

end
end JSP960.TrueFourCycle

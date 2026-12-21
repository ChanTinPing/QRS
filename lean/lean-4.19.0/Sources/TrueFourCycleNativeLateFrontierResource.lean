module

public import TrueFourCycleNativeOldWordBatch
public import TrueFourCycleNativeLateOldRosterDecodedReset
@[expose] public section

/-! The longest old-read prefix may end in an *eager* clock.
Only its earlier letters are enrolled. They attach to one real
ordinary resource already present at the stop, so the entire
known prefix can be included in the single stopped static
template at a cost of only one extra marked endpoint. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 5400000 in
theorem actual_old_frontier_read_selects_one_registered_endpoint
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hCh : Chronology (actualPresentation Root g os B hinit) seen old)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (e : HostEdge g) (w : List (OfferType (trimOffers os ban))) (b : ℕ)
    (hb : 1<b) (hbW : b≤w.length)
    (hRead : OldPrivateReadWord seed ban e old (w.take b)) :
    let P := actualPresentation Root g os B hinit
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let L := hCh.birthLog P hHost hCanon hs
    ∃ z∈ordinaryPhysicalSnapshot P seed seen old,
      z∉seed ∧ RegisteredPortWord L ban z (w.take (b-1)).reverse := by
  classical
  intro P hHost hs L
  obtain ⟨c,o,ho,hOff,hTag,hWord⟩ := hRead
  let roots := Set.range (fun j : Fin Js.length=>Js[j.val].root)
  have hCa : Causal nextCall (roots,∅) old := by
    obtain ⟨tail,hTail⟩ := hOld
    refine (hTail.symm ▸ mixedTrace_causal P D Js (roots,∅) ?_).prefix
    intro J hJ
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,congrArg MixedJob.root he⟩
  have hR : ∀ c∈roots,(physicalCall c).focus⊆seed := by
    rintro r ⟨j,rfl⟩
    exact (hRoots _ (List.getElem_mem j.isLt)).1
  obtain ⟨hAt,_,_,hLocalCa⟩ := actual_mixed_prefix_cut_blocks P D Js hOld seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  obtain ⟨j,hj⟩ := (hAt _).mp ho
  let part := cutMixedJobBlocks P D Js old.length j
  let r := Js[j.val].root
  have hPart : part⊆old := fun a ha=>(hAt a).mpr ⟨j,ha⟩
  have hBound := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen D Js
    hSeen hRoots old hOld []
  have hDepth (d : Call Root g os B) (a : Address Root g os B)
      (ha : Action.invoke d a∈part) : d.history.back.length<B :=
    ((hBound old ⟨[],by simp⟩ d a (hPart ha)).2).trans_le hD
  have hc : o.1=c := (catalog_mem.mp (hCh.read_focus_known_at_end P ho).1).1
  have hW := exact_private_word_just_before_eager_read ban e o hOff w b (by omega) hbW hWord
  rw [hc] at hW
  have ht : ordinaryPrivateTail ban c.history.back=(w.take (b-1)).reverse := by
    simpa only [privateCallWord,List.reverse_reverse] using congrArg List.reverse hW
  have hNon : ordinaryPrivateTail ban c.history.back≠[] := by
    intro h
    have he := congrArg List.length (ht.symm.trans h)
    rw [List.length_reverse,List.length_take,Nat.min_eq_left (by omega : b-1≤w.length),List.length_nil] at he
    omega
  have hReg := actual_clean_caller_has_canonical_word hinit hCh hCa hPart hCanon hAll hR ban hBan
    hClean r (hRoots _ (List.getElem_mem j.isLt)).1 (hRoots _ (List.getElem_mem j.isLt)).2
    (hLocalCa j) hDepth c o hj
  obtain ⟨i,hf⟩ := hReg.2 hNon
  change (physicalCall c).focus={L.bornEdge i false,L.bornEdge i true} at hf
  let a := L.bornEdge i false
  have ha : a∈(physicalCall c).focus := by simp [a,hf]
  refine ⟨a,?_,?_,?_⟩
  · rw [actual_ordinary_physical_snapshot_eq_birth_log P hHost seed seen old hCh hCanon hs]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,rfl⟩)
  · change L.bornEdge i false∉L.seed
    exact L.bornEdge_not_seed i false
  · exact ht ▸ hReg.1 a ha

end
end JSP960.TrueFourCycle

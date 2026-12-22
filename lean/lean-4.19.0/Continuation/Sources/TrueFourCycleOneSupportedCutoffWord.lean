module

public import TrueFourCycleTwoSupportedTerminalWord
public import TrueFourCycleNativeCutoffSupportedPath
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- True open physical cutoff, with exactly the types at clock < s. -/
def nativeCutoffDiscrepant {g : Graph} {os : List Offer} {d : ℕ}
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (s : ℝ) (e : HostEdge g) : Prop :=
    let lab := fun j=>(label j).val
    let x := nativeForwardClock label r
    let A := ChronologicalScan.prior (nativeForwardPriority label i r false) s (c4PhaseOrder lab (hybrid x d))
    let Z := ChronologicalScan.prior (nativeForwardPriority label i r true) s (c4PhaseOrder lab (hybrid (pointSwap i x) d))
    ((e.val∈(scan g A).1 ∧ e.val∉(scan g Z).1) ∨
      (e.val∈(scan g Z).1 ∧ e.val∉(scan g A).1))

set_option maxHeartbeats 2200000 in
theorem one_native_cutoff_difference_has_supported_paid_word
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (B k : ℕ) (s : ℝ)
    (hRaw : ∀ b : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r b) k)
    (e f : HostEdge g) (he : nativeCutoffDiscrepant label i r s e)
    (hf : f.val∈faceEdges (label i).val) :
    let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
    let scanAt := fun (v : HostEdge g) b =>
      (timed (twoRawForwardGetter (label i).val r b) catalog nextCall k
        (nativeTerminalRoot B v) s).1
    ∃ w : List (ForwardArm×Offer), w.length≤k ∧
      (∃ A : List Offer,w=A.map (Prod.mk .left)) ∧
      (e.val,f.val)∈forwardWordCharged (label i).val w ∧
      ∃ W : NativeForwardWord os label i w,
        W.namedActive g r ∧ StrictMono (fun j => r (W.key j,false)) ∧
        ∀ j : Fin w.length,
          let run := fun (b : Bool) =>
            (timed (twoRawForwardGetter (label i).val r b) catalog
              nextCall k (nextCall (W.caller B hinit j,W.key j)) (r (W.key j,false))).1
          let b := W.world B hinit k r j
          ∃ v : HostEdge g, (v=e ∨ v=f) ∧
            (W.key j).val∈invocationCode stamp (scanAt v b) ∧
            invocationCode stamp (run b)⊆invocationCode stamp (scanAt v b) := by
  classical
  intro stamp scanAt
  let P := actualPresentation Unit g os B hinit
  let pivot := (label i).val
  let p := nativeForwardPriority label i r false
  let gp (b : Bool) := nativeForwardPriority label i r b ∘ P.kind
  have hSame (b : Bool) (o : Address Unit g os B) (hAway : P.kind o≠pivot) :
      gp b o=p (P.kind o) := by
    change nativeForwardPriority label i r b o.2.val=nativeForwardPriority label i r false o.2.val
    rw [nativeForwardPriority_atom,nativeForwardPriority_atom]
    change o.2.val≠(label i).val at hAway
    simp [hAway]
  obtain ⟨bE,pathE,hE⟩ := native_edge_at_cutoff_has_alternating_path hinit hg ho label i r hr B k s hRaw e he
  obtain ⟨A,hA_len,hA_link,hA_time,hAE,hAMem⟩ :=
    backward_path_yields_one_forward_branch P pivot k (gp bE) (gp (!bE)) p s (hSame bE)
      (nativeTerminalRoot B e) e.val (nativeTerminalRoot_focus B e) pathE hE
  let w : List (ForwardArm×Offer) := A.map (Prod.mk .left)
  have hWl : forwardLeftProjection w=A := (marked_all_left A).1
  have hWr : forwardRightProjection w=[] := (marked_all_left A).2
  have hTime : w.Pairwise (fun a b => p a.2<p b.2) := by
    simpa only [w,List.pairwise_map] using hA_time
  have hMem (q : ForwardArm×Offer) (hq : q∈w) : q.2∈A := by
    obtain ⟨a,ha,hq'⟩ := List.mem_map.mp hq
    exact (congrArg Prod.snd hq') ▸ ha
  have hC : w∈forwardWordChoices os.toFinset w.length (pivot,pivot) := by
    apply forwardWordChoices_of_projection_chains
    · intro q hq
      exact List.mem_toFinset.mpr (hAMem _ (hMem q hq)).1
    · rwa [hWl]
    · rw [hWr]
      simp [forwardOrdinaryLinks]
  have hN : (w.map Prod.snd).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine hTime.imp (fun {a b} (h : p a.2<p b.2) (he : a.2=b.2) => ?_)
    exact (lt_irrefl (p b.2)) (by simpa only [he] using h)
  have hAway : ∀ a∈w,a.2≠pivot := fun a ha=>(hAMem _ (hMem a ha)).2.1
  let W : NativeForwardWord os label i w := ⟨hC,hN,hAway⟩
  have hTyped (j : Fin w.length) : (W.key j).val=(w.get j).2 := rfl
  have hOne (v : HostEdge g) (b : Bool) (path : List (Address Unit g os B))
      (hPath : PairedPivotPath (P.catalog ∘ P.next) P.kind pivot k (gp b) (gp (!b)) s
        (catalog (nativeTerminalRoot B v)) path)
      (j : Fin w.length) (a : Address Unit g os B) (ha : a∈path) (hT : a.2.val=(W.key j).val) :
      (∃ q∈activeTaggedDeleteTrace (trueFlaggedMark (fun j => (label j).val) i)
        (g.toFinset,g.toFinset) (twoClockOrder i (nativeForwardClock label r)),
        (label q.1).val=(W.key j).val) ∧
      let b' := W.world B hinit k r j
      (W.key j).val∈invocationCode stamp (scanAt v b') ∧
        invocationCode stamp (timed (twoRawForwardGetter pivot r b') catalog nextCall k
              (nextCall (W.caller B hinit j,W.key j)) (r (W.key j,false))).1⊆
          invocationCode stamp (scanAt v b') := by
    have hTy : a.2=W.key j := Subtype.ext hT
    have hSup := native_path_at_cutoff_nonpivot_support hinit hg ho label i r hr B k s hRaw v b path hPath
      a ha (fun hh => W.key_away j (hT.symm.trans hh))
    obtain ⟨hAct,hMark,hRun⟩ := hSup
    refine ⟨?_,?_,?_⟩
    · obtain ⟨q,hq,hQ⟩ := hAct
      exact ⟨q,hq,hQ.trans hT⟩
    · simpa only [hTy,stamp,scanAt,NativeForwardWord.world] using hMark
    · have hF := hRun (nextCall (W.caller B hinit j,W.key j))
        (forwardDecodedPivot pivot W.inPool j)
        (by rw [hTy]; exact forward_decoded_paid_focus B hinit pivot W.inPool W.noRepeated j)
        (by rw [hTy]; rfl)
      simpa only [hTy,stamp,scanAt,NativeForwardWord.world,pivot] using hF.2
  have hParts (j : Fin w.length) :
      (∃ q∈activeTaggedDeleteTrace (trueFlaggedMark (fun j => (label j).val) i)
        (g.toFinset,g.toFinset) (twoClockOrder i (nativeForwardClock label r)),
        (label q.1).val=(W.key j).val) ∧
      let b := W.world B hinit k r j
      ∃ v : HostEdge g,(v=e ∨ v=f) ∧
        (W.key j).val∈invocationCode stamp (scanAt v b) ∧
        invocationCode stamp (timed (twoRawForwardGetter pivot r b) catalog nextCall k
              (nextCall (W.caller B hinit j,W.key j)) (r (W.key j,false))).1⊆
          invocationCode stamp (scanAt v b) := by
    obtain ⟨_,_,a,ha,hT⟩ := hAMem _ (hMem (w.get j) (List.get_mem _ j))
    exact (hOne e bE pathE hE j a ha (hT.trans (hTyped j).symm)).imp id
      (fun h => ⟨e,Or.inl rfl,h⟩)
  refine ⟨w,by simpa only [w,List.length_map] using hA_len,⟨A,rfl⟩,?_,W,fun j => (hParts j).1,?_,fun j => (hParts j).2⟩
  · apply Finset.mem_product.mpr
    rw [hWl,hWr]
    exact ⟨hAE,hf⟩
  · intro j k hj
    have ht := (List.pairwise_iff_get.mp hTime) j k hj
    rw [←hTyped j,←hTyped k] at ht
    simpa only [p,nativeForwardPriority_atom,Bool.false_and] using ht

#print axioms one_native_cutoff_difference_has_supported_paid_word
end
end JSP960.TrueFourCycle

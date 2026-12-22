module

public import TrueFourCycleNativeTerminalSupport
public import TrueFourCycleBackwardOneForwardBranch
public import TrueFourCycleForwardNativeWordEvent
@[expose] public section

/-! Both final discrepant edges are covered by one fixed-roster paid
word. Each positive visit of its true accepting-world paid assays
is already present in one of the four original terminal scans. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeTerminalDiscrepant {g : Graph} {os : List Offer} {d : ℕ}
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (e : HostEdge g) : Prop :=
  let x := nativeForwardClock label r
  let lab := fun j => (label j).val
  let L := c4PhaseOrder lab (hybrid x d)
  let R := c4PhaseOrder lab (hybrid (pointSwap i x) d)
  (e.val∈(scan g L).1 ∧ e.val∉(scan g R).1) ∨ (e.val∈(scan g R).1 ∧ e.val∉(scan g L).1)

set_option maxHeartbeats 2200000 in
theorem two_native_terminal_differences_have_supported_paid_word
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (hUnit : ∀ q,r q≤1) (B k : ℕ)
    (hRaw : ∀ b : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r b) k)
    (e f : HostEdge g) (he : nativeTerminalDiscrepant label i r e)
    (hf : nativeTerminalDiscrepant label i r f) :
    let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
    let scanAt := fun (v : HostEdge g) b =>
      (timed (twoRawForwardGetter (label i).val r b) catalog nextCall k
        (nativeTerminalRoot B v) (2:ℝ)).1
    ∃ w : List (ForwardArm×Offer), w.length≤2*k ∧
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
  have hInj (T U : Offer) (hT : T∈os) (hU : U∈os) (h : p T=p U) : T=U := by
    let a : OfferType os := ⟨T,List.mem_toFinset.mpr hT⟩
    let b : OfferType os := ⟨U,List.mem_toFinset.mpr hU⟩
    change nativeForwardPriority label i r false a.val=nativeForwardPriority label i r false b.val at h
    rw [nativeForwardPriority_atom,nativeForwardPriority_atom] at h
    exact congrArg (fun q : OfferType os×Bool => q.1.val) (hr h)
  obtain ⟨bE,pathE,hE⟩ := native_terminal_edge_has_alternating_path hinit hg ho label i r hr hUnit B k hRaw e he
  obtain ⟨bF,pathF,hF⟩ := native_terminal_edge_has_alternating_path hinit hg ho label i r hr hUnit B k hRaw f hf
  obtain ⟨A,hA_len,hA_link,hA_time,hAE,hAMem⟩ :=
    backward_path_yields_one_forward_branch P pivot k (gp bE) (gp (!bE)) p (2:ℝ) (hSame bE)
      (nativeTerminalRoot B e) e.val (nativeTerminalRoot_focus B e) pathE hE
  obtain ⟨B₀,hB_len,hB_link,hB_time,hBE,hBMem⟩ :=
    backward_path_yields_one_forward_branch P pivot k (gp bF) (gp (!bF)) p (2:ℝ) (hSame bF)
      (nativeTerminalRoot B f) f.val (nativeTerminalRoot_focus B f) pathF hF
  let w := forwardMergeDedup p A B₀
  obtain ⟨hWl,hWr,hTime⟩ := forward_merge_dedup_properties p A B₀ hA_time hB_time
    (fun a ha b hb => hInj a b (hAMem a ha).1 (hBMem b hb).1)
  have hMem (q : ForwardArm×Offer) (hq : q∈w) : q.2∈A ∨ q.2∈B₀ := by
    have h := forward_some_projection w q hq
    rwa [hWl,hWr] at h
  have hC : w∈forwardWordChoices os.toFinset w.length (pivot,pivot) := by
    apply forwardWordChoices_of_projection_chains
    · intro q hq
      rcases hMem q hq with h|h
      · exact List.mem_toFinset.mpr (hAMem _ h).1
      · exact List.mem_toFinset.mpr (hBMem _ h).1
    · rw [hWl]
      exact hA_link
    · rw [hWr]
      exact hB_link
  have hN : (w.map Prod.snd).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine hTime.imp (fun {a b} (h : p a.2<p b.2) (he : a.2=b.2) => ?_)
    exact (lt_irrefl (p b.2)) (by simpa only [he] using h)
  have hAway : ∀ a∈w,a.2≠pivot := by
    intro a ha
    rcases hMem a ha with h|h
    · exact (hAMem _ h).2.1
    · exact (hBMem _ h).2.1
  let W : NativeForwardWord os label i w := ⟨hC,hN,hAway⟩
  have hLen := forward_word_length_le_projected_sum w
  rw [hWl,hWr] at hLen
  have hTyped (j : Fin w.length) : (W.key j).val=(w.get j).2 := rfl
  have hOne (v : HostEdge g) (b : Bool) (path : List (Address Unit g os B))
      (hPath : PairedPivotPath (P.catalog ∘ P.next) P.kind pivot k (gp b) (gp (!b)) 2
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
    have hSup := native_terminal_path_nonpivot_support hinit hg ho label i r hr B k hRaw v b path hPath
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
    rcases hMem (w.get j) (List.get_mem _ j) with hA|hB
    · obtain ⟨_,_,a,ha,hT⟩ := hAMem _ hA
      exact (hOne e bE pathE hE j a ha (hT.trans (hTyped j).symm)).imp id
        (fun h => ⟨e,Or.inl rfl,h⟩)
    · obtain ⟨_,_,a,ha,hT⟩ := hBMem _ hB
      exact (hOne f bF pathF hF j a ha (hT.trans (hTyped j).symm)).imp id
        (fun h => ⟨f,Or.inr rfl,h⟩)
  refine ⟨w,by omega,?_,W,fun j => (hParts j).1,?_,fun j => (hParts j).2⟩
  · apply Finset.mem_product.mpr
    rw [hWl,hWr]
    exact ⟨hAE,hBE⟩
  · intro j k hj
    have ht := (List.pairwise_iff_get.mp hTime) j k hj
    rw [←hTyped j,←hTyped k] at ht
    simpa only [p,nativeForwardPriority_atom,Bool.false_and] using ht

end
end JSP960.TrueFourCycle

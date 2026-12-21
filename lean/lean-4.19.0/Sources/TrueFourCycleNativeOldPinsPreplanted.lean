module

public import TrueFourCycleNativeOldCutMarks
@[expose] public section

/-! Not only the two paid spokes, but also the actual selected
incoming pin lies in the enlarged old seed. The terminal read
may be eager-only: its caller is the mark, and the pin associated
to a paid old row is strictly earlier than that frontier. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 3600000 in
theorem clean_old_invoked_pin_and_assay_preplanted
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (tag : HostEdge g)
    (full localTrace : CatalogTape Root g os B)
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal nextCall (roots,∅) full) (hSub : localTrace⊆full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed) (hr' : r.history.back=[])
    (hLocal : Causal nextCall ({r},∅) localTrace)
    (hDepth : ∀ c o,Action.invoke c o∈localTrace→c.history.back.length<B)
    (word : List (OfferType (trimOffers os ban))) (b : ℕ) (hb : 0<b) (hLen : b≤word.length)
    (d : Call Root g os B) (last : Address Root g os B) (hl : Action.read d last∈localTrace)
    (hOff : last.2.val∉ban)
    (hMark : addressGateWord (logicalPrivateAddress ban tag last hOff)=word.take b) :
    let P := actualPresentation Root g os B hinit
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
    let hs : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
    let L := hCh.birthLog P hHost hCanon hs
    ∃ e∈(physicalCall d).focus,
      ∀ M : Finset Edge,e∈M→∀ i : ℕ,0 < i→i+1<b→
        ∀ c o,Action.invoke c o∈localTrace→∀ hn : o.2.val∉ban,
        addressGateWord (logicalPrivateAddress ban tag o hn)=word.take (i+1)→
        (physicalCall c).focus⊆preplantRetainedPairs L (L.retainedBirths M) ∧
        faceEdges o.2.val⊆preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  intro P hHost hs L
  have hRegistered := actual_clean_caller_has_canonical_word hinit hCh hCa hSub hCanon hAll hRoots
    ban hBan hClean r hr hr' hLocal hDepth
  have hd := (hCh.read_focus_known_at_end P (hSub hl)).1
  obtain ⟨e,he,_⟩ := (catalog_mem.mp hd).2.2
  have hWordD : privateCallWord ban d=word.take (b-1) := by
    rw [←(catalog_mem.mp hd).1]
    exact exact_private_word_just_before_eager_read ban tag last hOff word b hb hLen hMark
  have hWD : ordinaryPrivateTail ban d.history.back=(word.take (b-1)).reverse := by
    simpa only [privateCallWord,List.reverse_reverse] using congrArg List.reverse hWordD
  have hEnd : RegisteredPortWord L ban e (word.take (b-1)).reverse := hWD ▸ (hRegistered d last hl).1 e he
  refine ⟨e,he,?_⟩
  intro M hM i hi hI c o hInv hn hW
  have hRead := invoke_member_keeps_caller_read hLocal hInv
  have hO := (hCh.invoked_face_known P (hSub hInv)).1
  have hId := (catalog_mem.mp hO).1
  have hRoom : o.1.history.back.length<B := hId.symm ▸ hDepth c o hInv
  have hWord : privateCallWord ban c=word.take i := by
    rw [←hId]
    have hW' := exact_private_word_just_before_eager_read ban tag o hn word (i+1) (by omega) (by omega) hW
    simpa only [Nat.add_sub_cancel] using hW'
  have hRet : e∈L.asResourceForest.retain M :=
    Finset.mem_filter.mpr ⟨hEnd.node_in_enrolled_host L ban,e,hM,.refl⟩
  have hPay (j : ℕ) (hPos : 0<j) (hBound : j≤b-1) (focus : Finset Edge)
      (hReg : ∀ f∈focus,RegisteredPortWord L ban f (word.take j).reverse) :
      focus⊆preplantRetainedPairs L (L.retainedBirths M) := by
    have hJ : j≤word.length := by omega
    have hNon : (word.take j).reverse≠[] := by
      intro hn
      have hL := congrArg List.length hn
      simp only [List.length_reverse,List.length_take,min_eq_left hJ,List.length_nil] at hL
      omega
    have hP : word.take j<+:word.take (b-1) := by
      simpa only [List.take_take,min_eq_left hBound] using (List.take_prefix j (word.take (b-1)))
    have hS : (word.take j).reverse<:+(word.take (b-1)).reverse := by
      obtain ⟨rest,hr⟩ := hP
      exact ⟨rest.reverse,by rw [←List.reverse_append,hr]⟩
    exact retained_old_paid_focus_preplanted L ban M _ _ _ hNon hS e hEnd hRet hReg
  have hRowWord : ordinaryPrivateTail ban c.history.back=(word.take i).reverse := by
    simpa only [privateCallWord,List.reverse_reverse] using congrArg List.reverse hWord
  have hC := hPay i hi (by omega) (physicalCall c).focus
    (fun f hf=>hRowWord ▸ (hRegistered c o hRead).1 f hf)
  refine ⟨hC,?_⟩
  have hOffSeed : ¬faceEdges o.2.val⊆seed := fun h=>hn ((hBan _ (List.mem_toFinset.mp o.2.property)).mpr h)
  obtain ⟨j,hSh,hUp,hF⟩ := clean_noncore_invocation_has_birth_step P hHost hCh hCa hCanon hAll hRoots
    os.toFinset (fun _=>List.mem_toFinset.mpr) hClean c o (hSub hInv) hOffSeed
  have hWordChild : ordinaryPrivateTail ban (nextCall o).history.back=(word.take (i+1)).reverse := by
    have hEq := congrArg List.reverse hW
    rw [private_read_word_eq,List.reverse_append,privateCallWord,List.reverse_reverse] at hEq
    rw [ordinary_tail_at_effective_child ban o hn hRoom]
    simpa only [List.reverse_singleton,List.singleton_append] using hEq
  have hNext : (physicalCall (nextCall o)).focus⊆preplantRetainedPairs L (L.retainedBirths M) := by
    apply hPay (i+1) (by omega) (by omega)
    intro f hf
    change f∈(P.data (P.next o)).focus at hf
    rw [hF,Finset.mem_insert,Finset.mem_singleton] at hf
    rw [←hWordChild,ordinary_tail_at_effective_child ban o hn hRoom,hId]
    rcases hf with rfl|rfl
    · exact .born j false _ hSh ((hRegistered c o hRead).1 _ hUp)
    · exact .born j true _ hSh ((hRegistered c o hRead).1 _ hUp)
  intro f hf
  by_cases hc : f∈(physicalCall c).focus
  · exact hC hc
  · exact hNext ((P.childFocus c o hO).symm ▸ Finset.mem_sdiff.mpr ⟨hf,hc⟩)

end
end JSP960.TrueFourCycle


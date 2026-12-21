module

public import TrueFourCycleNativePaidAncestorCover
@[expose] public section

/-! The actual stopped read at a private cut is enough to mark one
physical terminal resource. Its eager last gate may not have been
invoked; the marked resource is a spoke of the *caller*, not the
uninvoked offered triangle. All earlier paid requests on that word
then lie in the same retained induced old seed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

theorem exact_private_word_just_before_eager_read
    (ban : Finset Offer) (tag : HostEdge g) (o : Address Root g os B)
    (hoff : o.2.val∉ban) (word : List (OfferType (trimOffers os ban)))
    (b : ℕ) (hb : 0<b) (hLen : b≤word.length)
    (h : addressGateWord (logicalPrivateAddress ban tag o hoff)=word.take b) :
    privateCallWord ban o.1=word.take (b-1) := by
  rw [private_read_word_eq] at h
  have hL := congrArg List.length h
  simp only [List.length_append,List.length_singleton,List.length_take,Nat.min_eq_left hLen] at hL
  have hD : (privateCallWord ban o.1).length=b-1 := by omega
  have hP : privateCallWord ban o.1<+:word := by
    exact ((show privateCallWord ban o.1<+:privateCallWord ban o.1++[trimmedPresentType ban o.2 hoff]
      from ⟨_,rfl⟩).trans (h.symm ▸ List.take_prefix b word))
  exact (List.prefix_iff_eq_take.mp hP).trans (by rw [hD])

theorem RegisteredPortWord.node_in_enrolled_host
    (L : BirthLog m) (ban : Finset Offer) {r : Edge} {w : List (OfferType (trimOffers os ban))}
    (h : RegisteredPortWord L ban r w) : r∈L.asResourceForest.nodes := by
  cases h with
  | root h =>
    exact L.ordinaryWithin (Finset.mem_union_left _ h)
  | born i b _ _ _ => exact L.ordinaryWithin (L.bornEdge_ordinary i b)

set_option maxHeartbeats 2900000 in
theorem actual_last_private_read_marks_all_older_paid_focuses
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (tag : HostEdge g)
    (full localTrace : CatalogTape Root g os B)
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal nextCall (roots,∅) full)
    (hSub : localTrace⊆full)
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
      ∀ M : Finset Edge,e∈M→∀ i : ℕ,0 < i → i + 1 < b → ∀ c o,Action.read c o∈localTrace →
        privateCallWord ban c=word.take i → (physicalCall c).focus⊆preplantRetainedPairs L (L.retainedBirths M) := by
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
  intro M hM i hi hI c o ho hw
  have hW : ordinaryPrivateTail ban c.history.back=(word.take i).reverse := by
    simpa only [privateCallWord,List.reverse_reverse] using congrArg List.reverse hw
  have hNon : (word.take i).reverse≠[] := by
    intro hn
    have hL := congrArg List.length hn
    simp only [List.length_reverse,List.length_take,min_eq_left (show i≤word.length from by omega),
      List.length_nil] at hL
    omega
  have hIndex : i≤b-1 := by omega
  have hP : word.take i<+:word.take (b-1) := by
    simpa only [List.take_take,min_eq_left hIndex] using (List.take_prefix i (word.take (b-1)))
  have hSuffix : (word.take i).reverse<:+(word.take (b-1)).reverse := by
    obtain ⟨rest,hr⟩ := hP
    exact ⟨rest.reverse,by rw [←List.reverse_append,hr]⟩
  have hRet : e∈L.asResourceForest.retain M :=
    Finset.mem_filter.mpr ⟨hEnd.node_in_enrolled_host L ban,e,hM,.refl⟩
  exact retained_old_paid_focus_preplanted L ban M _ _ _ hNon hSuffix e hEnd hRet
    (fun f hf=>hW ▸ (hRegistered c o ho).1 f hf)

end
end JSP960.TrueFourCycle


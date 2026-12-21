module

public import TrueFourCycleNativeIntegerOmittedRows
@[expose] public section

/-! After the physical diagnostic, the positive continuation
is the *effective* recursion. It still has a real private port:
a named factor stays inside the preplanted core and the first
ordinary offer has exactly one attachment there. This fact does
not require the full physical support of that continuation to stay
free of extra edges. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def EffectiveCallerPort (seed : Finset Edge) (ban : Finset Offer) (c : Call Root g os B) : Prop :=
  (ordinaryPrivateTail ban c.history.back=[] ∧ (physicalCall c).focus⊆seed) ∨
    (ordinaryPrivateTail ban c.history.back≠[] ∧
      ∃ e : HostEdge g,∀ T : OfferType os,logicalSeedPort seed ban (c,T)=some e)

theorem effective_offcore_candidate_has_port
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (c : Call Root g os B) (hc : EffectiveCallerPort seed ban c)
    (o : Address Root g os B) (ho : o∈logicalEffectiveCatalog ban c) (off : o.2.val∉ban) :
    ∃ e : HostEdge g,logicalSeedPort seed ban o=some e := by
  classical
  have hCat := catalog_mem.mp (logical_effective_catalog_subset_raw ban c ho)
  rcases hc with ⟨hWord,hF⟩|⟨_,e,he⟩
  · obtain ⟨f,hf,ht⟩ := hCat.2.2
    let e : HostEdge g :=
      ⟨f,List.mem_toFinset.mpr ((actualPresentation Root g os B hinit).focusInHost c f hf)⟩
    have hT := List.mem_toFinset.mp o.2.property
    have hH : faceEdges o.2.val⊆g.toFinset := fun f hf=>
      List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit _ hT)) f (mem_faceEdges.mp hf))
    have heq : earliestLogicalFace ban o=o.2.val := by simp [earliestLogicalFace,hCat.1,hWord]
    exact ⟨e,logicalSeedPort_unique_when_present hAll ban o (heq.symm ▸ hH)
      (heq.symm ▸ fun h=>off ((hBan _ hT).mpr h)) e (hF hf) (heq.symm ▸ mem_faceEdges.mpr ht)⟩
  · have heq : (c,o.2)=o := Prod.ext hCat.1.symm rfl
    exact ⟨e,heq ▸ he o.2⟩

set_option maxHeartbeats 2200000 in
theorem effective_caller_port_preserved
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (c : Call Root g os B) (hc : EffectiveCallerPort seed ban c)
    (o : Address Root g os B) (ho : o∈logicalEffectiveCatalog ban c)
    (hLen : o.1.history.back.length<B) :
    EffectiveCallerPort seed ban (nextCall o) := by
  by_cases hp : o.2.val∈ban
  · left
    refine ⟨ordinaryPrivateTail_named_next_empty ban o hp,?_⟩
    have hCat := logical_effective_catalog_subset_raw ban c ho
    let P := actualPresentation Root g os B hinit
    have hF := P.childFocus c o hCat
    change (physicalCall (nextCall o)).focus=faceEdges o.2.val\(physicalCall c).focus at hF
    rw [hF]
    exact Finset.sdiff_subset.trans ((hBan _ (List.mem_toFinset.mp o.2.property)).mp hp)
  · right
    obtain ⟨e,he⟩ := effective_offcore_candidate_has_port hinit seed seen ban hAll hBan c hc o ho hp
    exact ⟨ordinaryPrivateTail_offcore_next_nonempty ban o hp (by omega),e,
      fun T=>(logicalSeedPort_along_private_child seed ban o hp hLen T).trans he⟩

set_option maxHeartbeats 2000000 in
theorem paired_effective_paid_steps_have_private_port
    (hinit : ∀ T∈os,Eligible g T) {T : Type*}
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (kind : Address Root g os B→T) (pivot : T)
    (depth : ℕ) (l r : Address Root g os B→ℝ) (t : ℝ) (c : Call Root g os B)
    (hc : EffectiveCallerPort seed ban c) (hCapacity : depth+c.history.back.length≤B)
    (L : List (Address Root g os B))
    (h : PairedPivotPath (logicalEffectiveCatalog ban∘nextCall) kind pivot depth l r t
      (logicalEffectiveCatalog ban c) L) :
    ∀ m∈pivotalPaidSteps nextCall c l r t L,m.2.1.2.val∉ban→
      ∃ e : HostEdge g,logicalSeedPort seed ban m.2.1=some e := by
  induction depth generalizing l r t c L with
  | zero => exact h.elim
  | succ k ih =>
    cases L with
    | nil => exact h.elim
    | cons a tail =>
      obtain ⟨ha,_,_,_,_,_,hRec⟩ := h
      rcases hRec with ⟨_,rfl⟩|⟨_,_,_,hRest⟩
      · simp [pivotalPaidSteps]
      · cases tail with
        | nil => cases k <;> exact hRest.elim
        | cons b bs =>
          have hA := (catalog_mem.mp (logical_effective_catalog_subset_raw ban c ha)).1
          have hLen : a.1.history.back.length<B := by rw [hA]; omega
          have hNew := effective_caller_port_preserved hinit seed seen ban hAll hBan c hc a ha hLen
          have hPush : (nextCall a).history.back=a.2::a.1.history.back := History.push_back_of_lt _ _ hLen
          have hCap : k+(nextCall a).history.back.length≤B := by rw [hPush,List.length_cons,hA]; omega
          intro m hm hoff
          simp only [pivotalPaidSteps,List.mem_cons] at hm
          rcases hm with rfl|hm
          · exact effective_offcore_candidate_has_port hinit seed seen ban hAll hBan c hc a ha hoff
          · exact ih r l (r a) (nextCall a) hNew hCap (b::bs) hRest m hm hoff

end
end JSP960.TrueFourCycle


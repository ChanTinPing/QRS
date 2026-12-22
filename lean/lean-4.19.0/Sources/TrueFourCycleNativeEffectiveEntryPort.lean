module

public import TrueFourCycleNativeActualOldDensityCompiled
@[expose] public section

/-! Outside a non-induced preplant the correct effective entry
port is the unique *currently focused* source edge, not a
chosen arbitrary seed edge of that candidate. This routing
also works at an immediate geometric diagnostic. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def effectiveEntryAddress (ban : Finset Offer) (e : HostEdge g) (T : OfferType os)
    (hT : T.val∉ban) : Address Unit g (trimOffers os ban) B :=
  (rootCall () {e},trimmedPresentType ban T hT)

theorem true_entry_candidate_has_one_currently_focused_edge
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call Root g os B) (hSup : supportedFocus c)
    (T : OfferType os) (hT : (c,T)∈catalog c) :
    ∃! e : HostEdge g,e∈c.focus ∧ e.val∈faceEdges T.val := by
  classical
  let Z := fun e : HostEdge g=>e∈c.focus∧T∈hostPrivateOffers hw c e
  have h : ∃! e,Z e := unique_eager_owner hw c hSup T hT
  have hNot : some T≠c.parent := ((candidate_exact_union hw c T).mp hT).elim
    (fun e he=>(in_hostPrivateOffers hw c e T).mp he.2 |>.1)
  obtain ⟨e,he,hu⟩ := h
  exact ⟨e,⟨he.1,((in_hostPrivateOffers hw c e T).mp he.2).2⟩,
    fun f hf=>hu f ⟨hf.1,(in_hostPrivateOffers hw c f T).mpr ⟨hNot,hf.2⟩⟩⟩

set_option maxHeartbeats 2200000 in
theorem effective_initial_re_root_has_actual_focus_even_if_preplant_not_induced
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call Root g os B) (hSup : supportedFocus c)
    (ban : Finset Offer) (T : OfferType os) (hT : (c,T)∈catalog c)
    (hOff : T.val∉ban) (hEmpty : ordinaryPrivateTail ban c.history.back=[])
    (hCap : c.history.back.length<B) :
    ∃ e : HostEdge g,e∈c.focus ∧
      e.val∈faceEdges T.val ∧
      (∀ f∈c.focus,f.val∈faceEdges T.val→f=e) ∧
      effectiveEntryAddress (B:=B) ban e T hOff∈catalog (rootCall () {e}) ∧
      logicalPrivateReroot ban e (nextCall (c,T))=
        nextCall (effectiveEntryAddress ban e T hOff) := by
  classical
  obtain ⟨e,he,hu⟩ := true_entry_candidate_has_one_currently_focused_edge hw c hSup T hT
  refine ⟨e,he.1,he.2,fun f hf hfT=>hu f ⟨hf,hfT⟩,?_,?_⟩
  · apply catalog_mem.mpr
    refine ⟨rfl,?_⟩
    change (some T.val≠none) ∧ ∃ a∈physicalFocus ({e}:Finset (HostEdge g)),a∈T.val.edges
    exact ⟨by simp,e.val,by simp [physicalFocus],mem_faceEdges.mp he.2⟩
  · have hB : (0:ℕ)<B := by omega
    have hOld : ordinaryPrivateTail ban (nextCall (c,T)).history.back=[trimmedPresentType ban T hOff] := by
      rw [ordinary_tail_at_effective_child ban (c,T) hOff hCap]
      simp [hEmpty]
    suffices hFocus : (nextCall (c,T)).focus=(nextCall (effectiveEntryAddress ban e T hOff)).focus by
      unfold logicalPrivateReroot
      simp only [hOld,List.cons_ne_nil,ite_false,hFocus,List.head?_cons]
      unfold nextCall effectiveEntryAddress
      simp only [rootCall,History.empty,History.push]
      have hTake : [trimmedPresentType ban T hOff].take B=[trimmedPresentType ban T hOff] :=
        List.take_of_length_le (by simp; omega)
      congr 1
      congr 1
      exact hTake.symm
    ext f
    change f ∈ (Finset.univ : Finset (HostEdge g)).filter
      (fun x => x.val ∈ T.val.edges ∧ x.val ∉ physicalFocus c.focus) ↔
      f ∈ (Finset.univ : Finset (HostEdge g)).filter
        (fun x => x.val ∈ T.val.edges ∧ x.val ∉ physicalFocus ({e} : Finset (HostEdge g)))
    constructor
    · intro hf
      have h := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_⟩
      intro hF
      have hEq : f.val = e.val := by
        simpa only [physicalFocus, Finset.map_singleton, Finset.mem_singleton,
          Function.Embedding.coeFn_mk] using hF
      exact h.2 (hEq.symm ▸ Finset.mem_map.mpr ⟨e, he.1, rfl⟩)
    · intro hf
      have h := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_⟩
      intro hF
      obtain ⟨u, hu', hE⟩ := Finset.mem_map.mp hF
      have hEq : u = f := Subtype.ext hE
      have hfEq : f = e := hu f ⟨hEq ▸ hu', mem_faceEdges.mpr h.1⟩
      apply h.2
      rw [hfEq]
      exact Finset.mem_map.mpr ⟨e, Finset.mem_singleton_self e, rfl⟩

end
end JSP960.TrueFourCycle


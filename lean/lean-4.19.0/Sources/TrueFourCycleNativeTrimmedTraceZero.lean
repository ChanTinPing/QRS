module

public import TrueFourCycleNativeCleanBirthVisit
@[expose] public section

/-! An off-core subscan of a clean preplanted tape is clean on its
own. Other jobs may have discovered some of those labels first
in the enclosing history, but each actually invoked noncore
face has the original recorded birth pivot. Thus no pair of
its inherited host edges becomes a spurious new extra. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem advance_mono_action_subset (P : Presentation O C g os)
    {seen : Finset ℕ} {u v : List (Action C O)} (h : u⊆v) :
    advance P seen u⊆advance P seen v := by
  classical
  simp only [advance_eq_seenAfter,seenAfter]
  intro x hx
  rcases Finset.mem_union.mp hx with ha|ha
  · exact Finset.mem_union_left _ ha
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨⟨c,o⟩,hco,rfl⟩ := List.mem_map.mp hi
    have hNew := mem_invocations_iff.mpr (h (mem_invocations_iff.mp hco))
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hNew)))

set_option maxHeartbeats 1800000 in
theorem true_clean_offcore_subscan_inherits_zero_extra
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen full=∅)
    (xs : List (Action C O)) (hSub : xs⊆full)
    (hOff : ∀ c o,Action.invoke c o∈xs → ¬faceEdges (P.kind o)⊆seed) :
    extraSnapshot P seed seen xs=∅ := by
  classical
  let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  let L := h.birthLog P hHost hCanon hSeed
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hEn : L.enrolled=advance P seen full := h.birthLog_enrolled P hHost hCanon hSeed
  apply Finset.sdiff_eq_empty_iff_subset.mpr
  intro e he
  obtain ⟨hE,h₁,h₂⟩ := Finset.mem_filter.mp he
  have hm := advance_mono_action_subset P (seen:=seen) hSub
  have heL : e∈within L.enrolled L.host := Finset.mem_filter.mpr ⟨hE,hEn.symm ▸ hm h₁,hEn.symm ▸ hm h₂⟩
  rw [←L.enrolled_partition,hEx,Finset.union_empty] at heL
  rcases Finset.mem_union.mp heL with heSeed|heBorn
  · exact Finset.mem_union_left _ heSeed
  · obtain ⟨⟨i,b⟩,_,heq⟩ := Finset.mem_image.mp heBorn
    change L.bornEdge i b=e at heq
    have hLabel : L.label i∈advance P seen xs := by
      have hB : L.label i∈edgeEnds e := by
        rw [←heq,BirthLog.bornEdge,edgeEnds_edge]; simp
      rcases Finset.mem_insert.mp hB with hQ|hQ
      · exact hQ.symm ▸ h₁
      · exact (Finset.mem_singleton.mp hQ).symm ▸ h₂
    have hLabelOld : L.label i∉seen := fun hN=>
      (Nat.ne_of_gt (L.freshRank i)) (L.initRank _ hN)
    have hAt : L.label i∈seenAfter seen (firstIntroductions seen (timelineVisits P xs)) := by
      rw [firstIntroductions_seenAfter]
      exact (advance_eq_seenAfter P seen xs) ▸ hLabel
    obtain ⟨v,hV,hLV⟩ := List.mem_map.mp
      (List.mem_toFinset.mp ((Finset.mem_union.mp hAt).resolve_left hLabelOld))
    change v.third=L.label i at hLV
    have hv : v∈timelineVisits P xs := (firstIntroductions_sublist _ _).subset hV
    obtain ⟨⟨c,o⟩,hCO,heV⟩ := List.mem_map.mp hv
    have hI : Action.invoke c o∈xs := mem_invocations_iff.mp hCO
    have heV : visit P c o=v := heV
    obtain ⟨j,hJ,hP⟩ := clean_noncore_invocation_has_original_birth_pivot P hHost h hc
      hCanon hAll hRoots offers hOffer hClean c o (hSub hI) (hOff c o hI)
    rw [heV] at hJ hP
    have eqI : j=i := L.labelInj (hJ.symm.trans hLV)
    subst j
    change ({v.pivot false,v.pivot true} : Finset ℕ)={L.parent i false,L.parent i true} at hP
    have hPort : L.parent i b∈({v.pivot false,v.pivot true} : Finset ℕ) := by
      rw [hP]
      cases b <;> simp
    apply Finset.mem_union_right
    apply mem_listedBirthEdges.mpr
    refine ⟨v,hV,?_⟩
    rcases Finset.mem_insert.mp hPort with hb|hb
    · exact ⟨false,by rw [hLV,←hb]; exact heq⟩
    · exact ⟨true,by rw [hLV,←Finset.mem_singleton.mp hb]; exact heq⟩

end
end JSP960.TrueFourCycle


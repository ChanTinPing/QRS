module

public import TrueFourCycleNativeLateGenuineExtraReclassify
public import BookJointSurvivalBirthPrefix
@[expose] public section

/-! Freeze the genuine preplant from a prefix, not with knowledge of
its continuation. The same relative-extra formula holds for every
later continuation; one needs no future-conditional independence to
transfer the geometrical two-extra charge. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem omittedPhysicalBirthEdges_stable_after_seen_prefix
    (P : Presentation O C g os) (seen ext : Finset ℕ) (pre later : List (Action C O))
    (hKnown : ext⊆advance P seen pre) :
    omittedPhysicalBirthEdges P seen ext (pre++later)=omittedPhysicalBirthEdges P seen ext pre := by
  unfold omittedPhysicalBirthEdges
  rw [timelineVisits_append,firstIntroductions_append,List.filter_append]
  have hEnd : ((firstIntroductions (seenAfter seen (timelineVisits P pre))
      (timelineVisits P later)).filter (fun v=>decide (v.third∈ext)))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨hv',hExt⟩ := List.mem_filter.mp hv
    have hh : v.third∈advance P seen pre := hKnown (of_decide_eq_true hExt)
    rw [advance_eq_seenAfter] at hh
    exact (firstIntroductions_no_initial _ _ hv') hh
  rw [hEnd,List.append_nil]

set_option maxHeartbeats 3800000 in
theorem genuine_preplant_from_prefix_reclassifies_every_continuation
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {pre : List (Action C O)}
    (h : Chronology P seen pre) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (M : Finset Edge) :
    let L := h.birthLog P hHost hCanon hSeed
    let C := L.retainedBirths (M∪L.incidentBirthMarks)
    let ext := C.image L.label
    let s := preplantRetainedPairs L C∪L.extra
    within (seen∪ext) g.toFinset=s ∧ seed⊆s ∧
      L.extra⊆s ∧ ∀ later : List (Action _ _),
          extraSnapshot P s (seen∪ext) (pre++later)=extraSnapshot P seed seen (pre++later) \ s := by
  classical
  intro L C ext s
  have hInd := retained_preplant_with_absorbed_extras_is_exact_induced_scaffold L
    (M∪L.incidentBirthMarks) Finset.subset_union_right
  have hSeedSub : seed⊆s := Finset.subset_union_left.trans Finset.subset_union_left
  have hPrev : ext⊆advance P seen pre := by
    have hen := h.birthLog_enrolled P hHost hCanon hSeed
    change L.enrolled=advance P seen pre at hen
    rw [←hen]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hCover : omittedPhysicalBirthEdges P seen ext pre⊆s := by
    intro e he
    obtain ⟨v,hv,b,hEq⟩ := mem_listedBirthEdges.mp he
    obtain ⟨hv',hvEx⟩ := List.mem_filter.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv'
    let i : Fin (firstIntroductions seen (timelineVisits P pre)).length := ⟨j,hj⟩
    have hV : L.label i∈ext := of_decide_eq_true hvEx
    obtain ⟨q,hQ,hq⟩ := Finset.mem_image.mp hV
    have hi : i∈C := L.labelInj hq ▸ hQ
    exact hEq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩))
  refine ⟨hInd,hSeedSub,Finset.subset_union_right,fun later=>?_⟩
  apply actual_preplant_extra_eq_old_sdiff_of_birth_coverage P seen ext (pre++later) seed s hSeedSub
  · rw [advance_append]
    exact hPrev.trans (advance_extends P _ _)
  · rwa [omittedPhysicalBirthEdges_stable_after_seen_prefix P seen ext pre later hPrev]

set_option maxHeartbeats 3800000 in
theorem genuine_preplant_after_first_contact_later_failure_pays_two_extras
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {pre later : List (Action C O)}
    (h : Chronology P seen (pre++later)) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (M : Finset Edge) :
    let L := (h.prefix P).birthLog P hHost hCanon hSeed
    let C := L.retainedBirths (M∪L.incidentBirthMarks)
    let ext := C.image L.label
    let s := preplantRetainedPairs L C∪L.extra
    L.extra.Nonempty → extraSnapshot P s (seen∪ext) (pre++later)≠∅ →
    2≤(extraSnapshot P seed seen (pre++later)).card := by
  classical
  intro L C ext s hOld hNew
  obtain ⟨e,he⟩ := hOld
  have hPrev : e∈extraSnapshot P seed seen pre := ((h.prefix P).extraSnapshot_eq P hHost hCanon hSeed).symm ▸ he
  have hAll := extraSnapshot_monotone_append P hHost h hCanon hSeed hPrev
  have hG := (genuine_preplant_from_prefix_reclassifies_every_continuation P hHost
    (h.prefix P) hCanon hSeed M).2.2.2 later
  change extraSnapshot P s (seen∪ext) (pre++later)=extraSnapshot P seed seen (pre++later) \ s at hG
  rw [hG] at hNew
  obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr hNew
  obtain ⟨hu₁,hu₂⟩ := Finset.mem_sdiff.mp hu
  exact Finset.one_lt_card.mpr ⟨u,hu₁,e,hAll,fun hEq=>hu₂ (hEq.symm ▸ Finset.mem_union_right _ he)⟩

end
end JSP960.TrueFourCycle


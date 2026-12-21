module

public import TrueFourCycleNativeReplayEnlargedSeed
public import TrueFourCycleNativeRetainedCoreClosure
@[expose] public section

/-! The original clean prefix can be charged after the entire
retained marked ancestry is put into the seed. All old relevant
host edges are already in the enlarged induced support; the
physical actions, clocks, and causality are unchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1400000 in
theorem actual_clean_retained_ancestry_replay_in_enlarged_seed
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hClean : extraSnapshot P seed seen full=∅) (M : Finset Edge) :
    let L := h.birthLog P hHost hCanon hSeed
    let enlargedSeen := preplantRetainedSeen L (L.retainedBirths M)
    let enlargedSeed := preplantRetainedPairs L (L.retainedBirths M)
    within enlargedSeen g.toFinset=enlargedSeed ∧ seed⊆enlargedSeed ∧
      Chronology P enlargedSeen full ∧ extraSnapshot P enlargedSeed enlargedSeen full=∅ := by
  classical
  intro L enlargedSeen enlargedSeed
  let sel := L.retainedBirths M
  let ext := sel.image L.label
  change within (seen∪ext) g.toFinset=enlargedSeed ∧ seed⊆enlargedSeed ∧
    Chronology P (seen∪ext) full ∧ extraSnapshot P enlargedSeed (seen∪ext) full=∅
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hInc : seed⊆enlargedSeed := Finset.subset_union_left
  refine ⟨actual_retained_ancestry_preplants_induced L M hEx,hInc,
    actual_chronology_enlarge_initial_seen P h ext,?_⟩
  apply actual_clean_replay_with_selected_labels_preplanted P seen ext full seed enlargedSeed hInc _ _ hClean
  · have hen := h.birthLog_enrolled P hHost hCanon hSeed
    change L.enrolled=advance P seen full at hen
    rw [←hen]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · intro v hv hV b
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    let i : Fin (firstIntroductions seen (timelineVisits P full)).length := ⟨j,hj⟩
    change L.label i∈ext at hV
    obtain ⟨q,hQ,hEq⟩ := Finset.mem_image.mp hV
    have hi : i∈sel := L.labelInj hEq ▸ hQ
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩)

end
end JSP960.TrueFourCycle


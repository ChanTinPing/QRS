module

public import TrueFourCycleNativeLateAbsorbPhysicalExtras
@[expose] public section

/-! Genuine side of the marked transfer: once every actual
extra edge is absorbed into its ancestry-closed induced
preplant, the entire unchanged true phase is clean relative
to that preplant. No future clock is fixed by a cut or redraw. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem actual_replay_clean_when_all_extra_edges_are_absorbed
    (P : Presentation O C g os)
    (seen ext : Finset ℕ) (xs : List (Action C O))
    (seed seed' : Finset Edge) (hSeed : seed⊆seed')
    (hKnown : ext⊆advance P seen xs)
    (hCover : ∀ v∈firstIntroductions seen (timelineVisits P xs),v.third∈ext →
        ∀ b : Bool,edge v.third (v.pivot b)∈seed')
    (hExtra : extraSnapshot P seed seen xs⊆seed') :
    extraSnapshot P seed' (seen∪ext) xs=∅ := by
  classical
  have hAdv : advance P (seen∪ext) xs=advance P seen xs := by
    rw [actual_advance_union_start,Finset.union_eq_left.mpr hKnown]
  apply Finset.sdiff_eq_empty_iff_subset.mpr
  rw [hAdv,firstIntroductions_union_filter]
  intro e he
  by_cases hNow : e∈seed∪listedBirthEdges (firstIntroductions seen (timelineVisits P xs))
  · rcases Finset.mem_union.mp hNow with heSeed|heBorn
    · exact Finset.mem_union_left _ (hSeed heSeed)
    · obtain ⟨v,hv,b,hvE⟩ := mem_listedBirthEdges.mp heBorn
      by_cases hE : v.third∈ext
      · exact Finset.mem_union_left _ (hvE ▸ hCover v hv hE b)
      · exact Finset.mem_union_right _
          (mem_listedBirthEdges.mpr ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true hE⟩,b,hvE⟩)
  · exact Finset.mem_union_left _ (hExtra (Finset.mem_sdiff.mpr ⟨he,hNow⟩))

set_option maxHeartbeats 2800000 in
theorem actual_capped_extra_replay_on_its_induced_absorbed_seed
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (M : Finset Edge) :
    let L := h.birthLog P hHost hCanon hSeed
    let chosen := L.retainedBirths (M∪L.incidentBirthMarks)
    let enlargedSeen := preplantRetainedSeen L chosen
    let enlargedSeed := preplantRetainedPairs L chosen∪L.extra
    (M∪L.incidentBirthMarks).card≤M.card+4*L.extra.card ∧
    within enlargedSeen g.toFinset=enlargedSeed ∧ (seed∪L.extra)⊆enlargedSeed ∧
      Chronology P enlargedSeen full ∧ extraSnapshot P enlargedSeed enlargedSeen full=∅ := by
  classical
  intro L chosen enlargedSeen enlargedSeed
  let ext := chosen.image L.label
  change (M∪L.incidentBirthMarks).card≤M.card+4*L.extra.card ∧
    within (seen∪ext) g.toFinset=enlargedSeed ∧ (seed∪L.extra)⊆enlargedSeed ∧
      Chronology P (seen∪ext) full ∧ extraSnapshot P enlargedSeed (seen∪ext) full=∅
  have hInc : seed⊆enlargedSeed := Finset.subset_union_left.trans Finset.subset_union_left
  have hEx : extraSnapshot P seed seen full⊆enlargedSeed := by
    rw [h.extraSnapshot_eq P hHost hCanon hSeed]
    exact Finset.subset_union_right
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add_left L.incidentBirthMarks_card _),
    retained_preplant_with_absorbed_extras_is_exact_induced_scaffold L _ Finset.subset_union_right,
    Finset.union_subset hInc Finset.subset_union_right,actual_chronology_enlarge_initial_seen P h ext,?_⟩
  apply actual_replay_clean_when_all_extra_edges_are_absorbed P seen ext full seed enlargedSeed hInc _ _ hEx
  · have hen := h.birthLog_enrolled P hHost hCanon hSeed
    change L.enrolled=advance P seen full at hen
    rw [←hen]
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · intro v hv hV b
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    let i : Fin (firstIntroductions seen (timelineVisits P full)).length := ⟨j,hj⟩
    change L.label i∈ext at hV
    obtain ⟨q,hQ,hEq⟩ := Finset.mem_image.mp hV
    have hi : i∈chosen := L.labelInj hEq ▸ hQ
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩))

end
end JSP960.TrueFourCycle

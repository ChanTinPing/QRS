module

public import TrueFourCycleNativeActualOpenReplayArms
@[expose] public section

/-! On the same true clocks and actions, preplanting the actual
open frame absorbs the unique extra and yields a clean replay.
Only the labels on the two chosen arms are added to the seed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}

theorem enrolled_pair_in_within {G : Finset Edge} {S : Finset ℕ} {x y : ℕ}
    (h : edge x y∈G) (hx : x∈S) (hy : y∈S) : edge x y∈within S G := by
  rcases le_total x y with hxy|hyx
  · rw [edge_of_le hxy] at h ⊢
    exact Finset.mem_filter.mpr ⟨h,hx,hy⟩
  · rw [edge_comm,edge_of_le hyx] at h ⊢
    exact Finset.mem_filter.mpr ⟨h,hy,hx⟩

private theorem arm_tip_mem {E : Enrollment} {v a x : ℕ}
    (A : SeedAnchoredRimArm E v a x) : x∈a::A.rest := by
  apply List.mem_of_getLast?
  exact A.endAt

set_option maxHeartbeats 17000000 in
theorem literal_open_frame_preplants_clean_same_actions
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset)
    (rim : Edge)
    (hOne : (h.birthLog P hHost hCanon hSeed).extra={rim})
    {v l r : ℕ} (hv : v∈seen) (hl : l∈seen) (hr : r∈seen)
    (hLeft : edge v l∈seed) (hRight : edge v r∈seed) :
    let L := h.birthLog P hHost hCanon hSeed
    let R := L.resourceRank rim
    let Q := trimBirthLog L R
    let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
    let A := BirthLog.ordinaryOnly Q hP
    ∀ F : SeedAnchoredOneExtraPath A.asEnrollment v l r rim,
      let S := insert v F.labels.toFinset
      let core := within S g.toFinset
      seen={v,l,r} →
      (S⊆advance P seen full) ∧ seed⊆core ∧ Chronology P S full ∧ extraSnapshot P core S full=∅ := by
  classical
  intro L R Q hP A F S core hSeen
  let ext := F.forward.rest.toFinset∪F.backward.rest.toFinset
  have hS : S=seen∪ext := by
    rw [hSeen]
    ext a
    simp only [S,ext,SeedAnchoredOneExtraPath.labels,Finset.mem_insert,List.mem_toFinset,
      List.mem_append,List.mem_cons,List.mem_reverse,Finset.mem_singleton,Finset.mem_union]
    tauto
  obtain ⟨hL,hLP⟩ := literal_arm_labels_known_and_parents_retained L R hP
    (L.initRank v hv) (L.initRank l hl) hLeft F.forward
  obtain ⟨hR,hRP⟩ := literal_arm_labels_known_and_parents_retained L R hP
    (L.initRank v hv) (L.initRank r hr) hRight F.backward
  have hLe : L.enrolled=advance P seen full := h.birthLog_enrolled P hHost hCanon hSeed
  have hExt : ext⊆L.enrolled := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · exact hL a (List.mem_cons_of_mem _ (List.mem_toFinset.mp ha))
    · exact hR a (List.mem_cons_of_mem _ (List.mem_toFinset.mp ha))
  have hSFull : S⊆advance P seen full := by
    rw [hS,←hLe]
    exact Finset.union_subset Finset.subset_union_left hExt
  have hCore : seed⊆core := by
    change seed⊆within S g.toFinset
    rw [hS]
    intro e he
    obtain ⟨hG,hx,hy⟩ := Finset.mem_filter.mp (hSeed he)
    exact Finset.mem_filter.mpr ⟨hG,Finset.mem_union_left _ hx,Finset.mem_union_left _ hy⟩
  have memLeft (a : ℕ) (ha : a∈l::F.forward.rest) : a∈S := by
    rw [hS]
    exact (List.mem_cons.mp ha).elim (fun he=>Finset.mem_union_left _ (he.symm ▸ hl))
      (fun ha=>Finset.mem_union_right _ (Finset.mem_union_left _ (List.mem_toFinset.mpr ha)))
  have memRight (a : ℕ) (ha : a∈r::F.backward.rest) : a∈S := by
    rw [hS]
    exact (List.mem_cons.mp ha).elim (fun he=>Finset.mem_union_left _ (he.symm ▸ hr))
      (fun ha=>Finset.mem_union_right _ (Finset.mem_union_right _ (List.mem_toFinset.mpr ha)))
  have hExtra : extraSnapshot P seed seen full⊆core := by
    rw [h.extraSnapshot_eq P hHost hCanon hSeed,hOne]
    apply Finset.singleton_subset_iff.mpr
    have hX : rim∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
    have hIn : rim∈g.toFinset := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).1
    exact F.rimEdge ▸ enrolled_pair_in_within (F.rimEdge.symm ▸ hIn)
      (memLeft _ (arm_tip_mem F.forward)) (memRight _ (arm_tip_mem F.backward))
  refine ⟨hSFull,hCore,hS.symm ▸ actual_chronology_enlarge_initial_seen P h ext,?_⟩
  rw [hS]
  apply actual_replay_clean_when_all_extra_edges_are_absorbed P seen ext full seed core hCore
    (hLe ▸ hExt) _ hExtra
  intro v' hV hv' b'
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hV
  let i : Fin (firstIntroductions seen (timelineVisits P full)).length := ⟨j,hj⟩
  change L.label i∈ext at hv'
  change edge (L.label i) (L.parent i b')∈within S g.toFinset
  have hKnown := (Finset.mem_filter.mp (L.ordinaryWithin (L.bornEdge_ordinary i b'))).1
  apply enrolled_pair_in_within hKnown
  · rw [hS]
    exact Finset.mem_union_right _ hv'
  · have hB : L.parent i b'∈L.backSlots (L.label i) := by
      erw [L.backSlots_at_birth i]
      cases b' <;> simp
    rcases Finset.mem_union.mp hv' with hA|hB'
    · rcases hLP _ (List.mem_toFinset.mp hA) _ hB with eq|hA'
      · exact eq.symm ▸ (hS.symm ▸ Finset.mem_union_left ext hv)
      · exact memLeft _ hA'
    · rcases hRP _ (List.mem_toFinset.mp hB') _ hB with eq|hB''
      · exact eq.symm ▸ (hS.symm ▸ Finset.mem_union_left ext hv)
      · exact memRight _ hB''

end
end JSP960.TrueFourCycle


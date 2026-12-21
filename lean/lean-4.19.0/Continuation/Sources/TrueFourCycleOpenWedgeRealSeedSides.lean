module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeIndexedReplay
public import BookJointSurvivalZeroExtra

public import BookSingleSurvivalAllPairPool
@[expose] public section

/-! A nonempty ordinary arm certifies its seed spoke using the
actual first birth, not an imagined eligible augmenting triangle. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.AllPairPool
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 9000000 in
theorem nonempty_actual_open_arm_seed_in_real_offer
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (rim : Edge)
    (hOne : (h.birthLog P hHost hCanon hSeed).extra={rim})
    {v a x : ℕ} (hv : v∈seen) (ha : a∈seen) :
    let L := h.birthLog P hHost hCanon hSeed
    let R := L.resourceRank rim
    let Q := trimBirthLog L R
    let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
    let A := BirthLog.ordinaryOnly Q hP
    ∀ F : SeedAnchoredRimArm A.asEnrollment v a x, F.rest≠[] →
      ∃ W∈os,edge v a∈faceEdges W := by
  classical
  intro L R Q hP A F hRest
  have hvR : L.rank v=0 := L.initRank v hv
  have haR : L.rank a=0 := L.initRank a ha
  have hAsc := ordinaryAnchorLink_simple_from_rank_zero
    (show A.rank v=0 from hvR) (show A.rank a=0 from haR) F.rest F.edges F.simple
  cases hList : F.rest with
  | nil => exact (hRest hList).elim
  | cons b bs =>
    rw [hList] at hAsc
    have hAB := lift_trimmed_ascending_anchorLink L R hP (List.chain'_cons.mp hAsc).1
    have hSlot := ordinary_anchor_link_is_two_actual_backslots hvR hAB
    have hA : ordinaryAnchorLink L.asEnrollment v a b := hAB.1
    have hbR : 0<L.rank b := by
      have hb := hAB.2
      change L.rank a<L.rank b at hb
      omega
    obtain ⟨W,hW⟩ := offer_exists_on_three b v a hA.2.1 hA.2.2.1 hA.1
    have hB : L.asEnrollment.birthFace W := by
      refine ⟨b,by rw [hW]; simp,hbR,?_⟩
      change faceVerts W=insert b (L.asEnrollment.parents b)
      rw [hW,hSlot]
    obtain ⟨c,o,ho,he⟩ := h.birthFace_was_invoked P hHost hCanon hSeed hB
    obtain ⟨pre,suf,hFull⟩ := List.append_of_mem ho
    have hAt := (hFull ▸ h : Chronology P seen (pre++Action.invoke c o::suf)).at_invoke P
    have hWo : W∈os := he ▸ (P.sound c o hAt.1).1
    exact ⟨W,hWo,edge_mem_faceEdges_iff.mpr
      ⟨by rw [hW]; simp,by rw [hW]; simp,hA.1.symm⟩⟩

set_option maxHeartbeats 9000000 in
theorem nonempty_open_arm_seed_from_physical_birth_pool
    {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (hPool : ∀ W : Offer,L.asEnrollment.birthFace W→W∈offers)
    (rim : Edge) (hOne : L.extra={rim})
    {v a x : ℕ} (hvR : L.rank v=0) (haR : L.rank a=0) :
    let R := L.resourceRank rim
    let Q := trimBirthLog L R
    let hP := trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
    let A := BirthLog.ordinaryOnly Q hP
    ∀ F : SeedAnchoredRimArm A.asEnrollment v a x, F.rest≠[] →
      ∃ W∈offers,edge v a∈faceEdges W := by
  classical
  intro R Q hP A F hRest
  have hAsc := ordinaryAnchorLink_simple_from_rank_zero
    (show A.rank v=0 from hvR) (show A.rank a=0 from haR) F.rest F.edges F.simple
  cases hList : F.rest with
  | nil => exact (hRest hList).elim
  | cons b bs =>
    rw [hList] at hAsc
    have hAB := lift_trimmed_ascending_anchorLink L R hP (List.chain'_cons.mp hAsc).1
    have hSlot := ordinary_anchor_link_is_two_actual_backslots hvR hAB
    have hA : ordinaryAnchorLink L.asEnrollment v a b := hAB.1
    have hbR : 0<L.rank b := by
      have hb := hAB.2
      change L.rank a<L.rank b at hb
      omega
    obtain ⟨W,hW⟩ := offer_exists_on_three b v a hA.2.1 hA.2.2.1 hA.1
    have hB : L.asEnrollment.birthFace W := by
      refine ⟨b,by rw [hW]; simp,hbR,?_⟩
      change faceVerts W=insert b (L.asEnrollment.parents b)
      rw [hW,hSlot]
    have hWo : W∈offers := hPool _ hB
    exact ⟨W,hWo,edge_mem_faceEdges_iff.mpr
      ⟨by rw [hW]; simp,by rw [hW]; simp,hA.1.symm⟩⟩

theorem actual_birth_face_pool_membership
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (T : Offer)
    (hB : (h.birthLog P hHost hCanon hSeed).asEnrollment.birthFace T) :
    T∈os.toFinset := by
  obtain ⟨c,o,ho,he⟩ := h.birthFace_was_invoked P hHost hCanon hSeed hB
  obtain ⟨pre,suf,hFull⟩ := List.append_of_mem ho
  have hAt := (hFull ▸ h : Chronology P seen (pre++Action.invoke c o::suf)).at_invoke P
  exact List.mem_toFinset.mpr (he ▸ (P.sound c o hAt.1).1)

theorem missing_seed_is_closure_of_real_open_arms
    {T : Offer} {fake : Edge} {L v : ℕ} (xs : Fin (L+1)↪ℕ)
    (hT : faceEdges T=conePathSeed v xs) (hf : fake∈faceEdges T)
    (hNo : ∀ W∈os,fake∉faceEdges W)
    (hLeft : ∃ W∈os,coneSpoke v xs 0∈faceEdges W)
    (hRight : ∃ W∈os,coneSpoke v xs (Fin.last L)∈faceEdges W) :
    fake=conePathClosure xs := by
  rw [hT,conePathSeed] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|he|he
  · rfl
  · obtain ⟨W,hW,hE⟩ := hLeft
    exact (hNo W hW (he.symm ▸ hE)).elim
  · obtain ⟨W,hW,hE⟩ := hRight
    exact (hNo W hW (he.symm ▸ hE)).elim

end
end JSP960.TrueFourCycle

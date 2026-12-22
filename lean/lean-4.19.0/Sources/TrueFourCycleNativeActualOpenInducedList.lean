module

public import TrueFourCycleNativeActualOpenReplay
@[expose] public section

/-! Exact host induced support of an actual open path, in list form.
The only nonordinary edge is its selected rim. This is the full
host preplant, not merely the edges used by a positive path. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section

def physicalListRims (p : List ℕ) : Finset Edge := by
  classical
  exact ((p.toFinset.product p.toFinset).filter
    (fun u : ℕ×ℕ=> [u.1,u.2]<:+:p)).image (fun u=>edge u.1 u.2)

theorem mem_physicalListRims {p : List ℕ} {e : Edge} :
    e∈physicalListRims p ↔ ∃ x y, [x,y]<:+:p ∧ edge x y=e := by
  classical
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact ⟨u.1,u.2,(Finset.mem_filter.mp hu).2,rfl⟩
  · rintro ⟨x,y,h,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,h⟩,rfl⟩
    · exact List.mem_toFinset.mpr (h.subset (by simp))
    · exact List.mem_toFinset.mpr (h.subset (by simp))

private theorem ordinaryChain_of_infix_pair
    {E : Enrollment} {v : ℕ} {p : List ℕ} (h : p.IsChain (ordinaryAnchorLink E v))
    {x y : ℕ} (hxy : [x,y]<:+:p) : ordinaryAnchorLink E v x y := by
  exact (List.isChain_cons_cons.mp (h.infix hxy)).1

def lift_trimmed_seed_anchored_arm
    {m : ℕ} (L : BirthLog m) (R : ℕ)
    (hP : ∀ i,pivotResource (trimBirthLog L R) i∈(trimBirthLog L R).ordinary)
    {v a x : ℕ} (F : SeedAnchoredRimArm (BirthLog.ordinaryOnly (trimBirthLog L R) hP).asEnrollment v a x) :
    SeedAnchoredRimArm L.asEnrollment v a x := by
  refine ⟨F.rest,F.simple,F.edges.imp (fun b c h=>?_ ),F.endAt⟩
  obtain ⟨hb,hc,hbc,hB,hC,hBC,hNot⟩ := h
  have lift (f : Edge) (hf : f∈(trimBirthLog L R).ordinary) : f∈L.ordinary :=
    ((trimBirthLog_ordinary_iff L R f).mp hf).1
  exact ⟨hb,hc,hbc,lift _ hB,lift _ hC,lift _ hBC,hNot⟩

set_option maxHeartbeats 12000000 in
theorem actual_open_frame_exact_list_induced
    {m : ℕ} (L : BirthLog m) {T : Offer} {rim : Edge}
    (hI : L.initial=faceVerts T) (hSeed : L.seed=faceEdges T)
    (hOne : L.extra={rim})
    {v r s : ℕ} (hT : faceVerts T={v,r,s})
    (hv : v≠r) (hs : v≠s)
    (F : SeedAnchoredOneExtraPath L.asEnrollment v r s rim) :
    let p := r::F.forward.rest
    let q := s::F.backward.rest
    let S := insert v F.labels.toFinset
    within S L.host = insert rim (L.seed ∪ (F.labels.toFinset.image (edge v)) ∪
      (physicalListRims p ∪ physicalListRims q)) := by
  classical
  intro p q S
  have hXR : edge v r∈L.seed := by
    rw [hSeed]
    exact edge_mem_faceEdges_iff.mpr ⟨by rw [hT]; simp,by rw [hT]; simp,hv⟩
  have hXS : edge v s∈L.seed := by
    rw [hSeed]
    exact edge_mem_faceEdges_iff.mpr ⟨by rw [hT]; simp,by rw [hT]; simp,hs⟩
  have hV : v∈L.initial := by rw [hI,hT]; simp
  have hR : r∈L.initial := by rw [hI,hT]; simp
  have hS : s∈L.initial := by rw [hI,hT]; simp
  have hLift (a : ℕ) : a∈S ↔ a=v∨a∈p∨a∈q := by
    simp only [S,p,q,SeedAnchoredOneExtraPath.labels,Finset.mem_insert,List.mem_toFinset,
      List.mem_append,List.mem_reverse]
  have hJoin (a : ℕ) : a∈F.labels ↔ a∈p∨a∈q := by
    simp only [p,q,SeedAnchoredOneExtraPath.labels,List.mem_append,List.mem_reverse]
  have hSpoke : ∀ a∈F.labels,edge v a∈L.ordinary := by
    intro a ha
    rcases (hJoin a).mp ha with ha|ha
    · exact anchorLink_chain_has_ordinary_spokes F.forward.rest (Finset.mem_union_left _ hXR) F.forward.edges a ha
    · exact anchorLink_chain_has_ordinary_spokes F.backward.rest (Finset.mem_union_left _ hXS) F.backward.edges a ha
  have hSpokesKnown : S⊆L.enrolled := by
    intro a ha
    rcases ((hLift a).mp ha) with rfl|hA|hA
    · exact Finset.mem_union_left _ hV
    · exact endpoint_enrolled_of_ordinary L (hSpoke a ((hJoin a).mpr (Or.inl hA))) (by simp)
    · exact endpoint_enrolled_of_ordinary L (hSpoke a ((hJoin a).mpr (Or.inr hA))) (by simp)
  have hostOrd (e : Edge) (he : e∈L.ordinary) : e∈L.host :=
    (Finset.mem_filter.mp (L.ordinaryWithin he)).1
  have leftM (a : ℕ) (h : a∈p) : a∈S := (hLift a).mpr (Or.inr (Or.inl h))
  have rightM (a : ℕ) (h : a∈q) : a∈S := (hLift a).mpr (Or.inr (Or.inr h))
  have hLeft (e : Edge) (he : e∈physicalListRims p) : e∈within S L.host := by
    obtain ⟨x,y,hI,rfl⟩ := mem_physicalListRims.mp he
    exact enrolled_pair_in_within (hostOrd _ (ordinaryChain_of_infix_pair F.forward.edges hI).2.2.2.2.2.1)
      (leftM _ (hI.subset (by simp))) (leftM _ (hI.subset (by simp)))
  have hRight (e : Edge) (he : e∈physicalListRims q) : e∈within S L.host := by
    obtain ⟨x,y,hI,rfl⟩ := mem_physicalListRims.mp he
    exact enrolled_pair_in_within (hostOrd _ (ordinaryChain_of_infix_pair F.backward.edges hI).2.2.2.2.2.1)
      (rightM _ (hI.subset (by simp))) (rightM _ (hI.subset (by simp)))
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨hE,ha,hb⟩ := Finset.mem_filter.mp he
    have hBig : e∈within L.enrolled L.host := Finset.mem_filter.mpr ⟨hE,hSpokesKnown ha,hSpokesKnown hb⟩
    have hCanon := L.hostCanonical e hE
    have hSort : edge e.1 e.2=e := edge_of_le hCanon.le
    rw [←L.enrolled_partition, Finset.mem_union] at hBig
    rcases hBig with hO|hX
    · have hShape := clean_open_two_arms_no_hidden_ordinary_edge
        (L.initRank _ hV) (L.initRank _ hR) (L.initRank _ hS) F.forward F.backward
        ((hLift _).mp ha) ((hLift _).mp hb) (hSort.symm ▸ hO)
      have outSide (e : Edge) (hIn : e∈L.seed ∪ F.labels.toFinset.image (edge v) ∪
          (physicalListRims p ∪ physicalListRims q)) :
          e∈insert rim (L.seed ∪ F.labels.toFinset.image (edge v) ∪ (physicalListRims p ∪ physicalListRims q)) :=
        Finset.mem_insert_of_mem hIn
      rcases hShape with hE'|hA|hB|hE'|hE'|hE'|hE'
      · exact outSide _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hSort ▸ hE')))
      · have hb' : e.2∈F.labels := (hJoin _).mpr (((hLift _).mp hb).resolve_left
          (fun h=>hCanon.ne (hA.trans h.symm)))
        exact outSide _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e.2,List.mem_toFinset.mpr hb',hA ▸ hSort⟩)))
      · have ha' : e.1∈F.labels := (hJoin _).mpr (((hLift _).mp ha).resolve_left
          (fun h=>hCanon.ne (h.trans hB.symm)))
        exact outSide _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e.1,List.mem_toFinset.mpr ha',hB ▸ ((edge_comm _ _).trans hSort)⟩)))
      · exact outSide _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (mem_physicalListRims.mpr ⟨_,_,hE',hSort⟩)))
      · exact outSide _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (mem_physicalListRims.mpr ⟨_,_,hE',(edge_comm _ _).trans hSort⟩)))
      · exact outSide _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (mem_physicalListRims.mpr ⟨_,_,hE',hSort⟩)))
      · exact outSide _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (mem_physicalListRims.mpr ⟨_,_,hE',(edge_comm _ _).trans hSort⟩)))
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hOne ▸ hX)))
  · intro e he
    rcases Finset.mem_insert.mp he with hEq|he
    · subst e
      have heX : rim∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
      have heH := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heX).1).1
      exact F.rimEdge ▸ enrolled_pair_in_within (F.rimEdge.symm ▸ heH)
        (leftM _ (List.mem_of_getLast? F.forward.endAt)) (rightM _ (List.mem_of_getLast? F.backward.endAt))
    · rcases Finset.mem_union.mp he with he|he
      · rcases Finset.mem_union.mp he with he|he
        · have hWithin := Finset.mem_filter.mp (L.seedWithin he)
          have hIn : L.initial⊆S := by
            rw [hI,hT]
            intro a ha
            simp only [Finset.mem_insert,Finset.mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact (hLift _).mpr (Or.inl rfl)
            · exact leftM _ List.mem_cons_self
            · exact rightM _ List.mem_cons_self
          exact Finset.mem_filter.mpr ⟨hWithin.1,hIn hWithin.2.1,hIn hWithin.2.2⟩
        · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
          have hA := List.mem_toFinset.mp ha
          exact enrolled_pair_in_within (hostOrd _ (hSpoke a hA))
            ((hLift _).mpr (Or.inl rfl)) ((hLift _).mpr (Or.inr ((hJoin _).mp hA)))
      · exact (Finset.mem_union.mp he).elim (hLeft _) (hRight _)

end
end JSP960.TrueFourCycle


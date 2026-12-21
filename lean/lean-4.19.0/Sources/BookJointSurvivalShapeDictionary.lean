module

public import BookJointSurvivalShapeEntropy
@[expose] public section

/-! Deterministic label/edge dictionaries for the finite codebook.
Every extra endpoint is paid as a reference by a reconstruction order
independent of the chronological tape. Every geometric cut mark is
already a resource of the charged scaffold. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def dictionaryRead {A : Type*} (S : Finset A) {cap : ℕ}
    (fallback : A) (i : Fin cap) : A :=
  if h : i.val < S.card then ((S.equivFin).symm ⟨i.val,h⟩).val else fallback

noncomputable def dictionaryRef {A : Type*} (S : Finset A) {cap : ℕ}
    (hCap : S.card ≤ cap) (x : S) : Fin cap :=
  Fin.castLE hCap (S.equivFin x)

theorem dictionary_roundtrip {A : Type*} (S : Finset A) {cap : ℕ}
    (hCap : S.card ≤ cap) (fallback : A) (x : S) :
    dictionaryRead S fallback (dictionaryRef S hCap x) = x.val := by
  have h := (S.equivFin x).isLt
  simp [dictionaryRead,dictionaryRef,h]

noncomputable def dictionaryTotalRef {A : Type*} (S : Finset A) {cap : ℕ}
    (hCap : S.card ≤ cap) (positive : 0 < cap) (x : A) : Fin cap := by
  classical
  exact if h : x ∈ S then dictionaryRef S hCap ⟨x,h⟩ else ⟨0,positive⟩

theorem dictionary_total_roundtrip {A : Type*} (S : Finset A) {cap : ℕ}
    (hCap : S.card ≤ cap) (positive : 0 < cap) (fallback : A) (x : A) (hx : x ∈ S) :
    dictionaryRead S fallback (dictionaryTotalRef S hCap positive x) = x := by
  classical
  simpa only [dictionaryTotalRef,dite_eq_left hx] using dictionary_roundtrip S hCap fallback ⟨x,hx⟩

def ShapeStreams.birthKeys {R : Type*} (S : ShapeStreams ℕ R) : Finset ℕ :=
  S.newborn.toFinset

theorem BirthLog.birthKeys_eq {m : ℕ} (L : BirthLog m) {R : Type*}
    (marks : Finset Edge) (rootRef : Edge → R)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p) :
    (F.streams (L.shapeWord L.label rootRef)).birthKeys = (L.retainedBirths marks).image L.label := by
  classical
  have hLoop (G : LabelledPlane (Edge ⊕ Fin m)) (v : ℕ) :
      v ∈ (G.streams (L.shapeWord L.label rootRef)).newborn ↔
        ∃ i : Fin m, (.inr i : Edge ⊕ Fin m) ∈ G.preorder ∧ L.label i = v := by
    induction G with
    | nil => simp [LabelledPlane.streams,ShapeStreams.empty,LabelledPlane.preorder]
    | cons x c s hc hs =>
      simp only [LabelledPlane.streams,ShapeStreams.cat,LabelledPlane.preorder,List.mem_append,hc,hs]
      cases x with
      | inl e =>
        cases hC : L.birthCode e <;> simp only [BirthLog.shapeWord,hC,List.not_mem_nil,
          false_or,List.mem_cons,Sum.inr_ne_inl,List.mem_append]
        all_goals
          constructor
          · rintro (⟨i,hi,hv⟩ | ⟨i,hi,hv⟩)
            · exact ⟨i,Or.inl hi,hv⟩
            · exact ⟨i,Or.inr hi,hv⟩
          · rintro ⟨i,(hi | hi),hv⟩
            · exact Or.inl ⟨i,hi,hv⟩
            · exact Or.inr ⟨i,hi,hv⟩
      | inr i =>
        simp only [BirthLog.shapeWord,List.mem_cons,List.not_mem_nil,or_false,
          Sum.inr.injEq,List.mem_append]
        constructor
        · rintro (rfl | h | h)
          · exact ⟨i,Or.inl rfl,rfl⟩
          · obtain ⟨j,hj,he⟩ := h
            exact ⟨j,Or.inr (Or.inl hj),he⟩
          · obtain ⟨j,hj,he⟩ := h
            exact ⟨j,Or.inr (Or.inr hj),he⟩
        · rintro ⟨j,(rfl | h | h),he⟩
          · exact Or.inl he.symm
          · exact Or.inr (Or.inl ⟨j,h,he⟩)
          · exact Or.inr (Or.inr ⟨j,h,he⟩)
  ext v
  simp only [ShapeStreams.birthKeys,List.mem_toFinset,hLoop,Finset.mem_image]
  have hB (i : Fin m) : (.inr i : Edge ⊕ Fin m) ∈ F.preorder ↔ i ∈ L.retainedBirths marks := by
    rw [F.mem_preorder_iff none]
    simp only [hT]
    simp [BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding]
  simp only [hB]

theorem BirthLog.repairMarks_ordinary {m : ℕ} (L : BirthLog m) (offers : Finset Offer) :
    L.repairMarks offers ⊆ L.ordinary := by
  classical
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp h
      obtain ⟨t,ht,hF⟩ := Finset.mem_biUnion.mp hg
      exact (Finset.mem_filter.mp ht).2.2.1 hF
    · obtain ⟨t,_,hT⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_inter.mp hT).2
  · obtain ⟨v,_,hM⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,hP,hEq⟩ := Finset.mem_image.mp hM
    by_cases hb : ∃ i, L.label i = v
    · obtain ⟨i,rfl⟩ := hb
      rw [L.backSlots_at_birth] at hP
      simp only [Finset.mem_insert,Finset.mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact hEq ▸ L.bornEdge_ordinary i false
      · exact hEq ▸ L.bornEdge_ordinary i true
    · simp [BirthLog.backSlots,hb] at hP

theorem BirthLog.repairMarks_on_scaffold {m : ℕ} (L : BirthLog m) (offers : Finset Offer) :
    L.repairMarks offers ⊆ L.scaffold (L.retainedBirths (L.repairMarks offers)) L.extra := by
  classical
  intro e he
  rcases Finset.mem_union.mp (L.repairMarks_ordinary offers he) with hS | hB
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hS)
  · obtain ⟨⟨i,b⟩,_,h⟩ := Finset.mem_image.mp hB
    change L.bornEdge i b = e at h
    subst e
    have hRet : L.bornEdge i b ∈ L.asResourceForest.retain (L.repairMarks offers) :=
      Finset.mem_filter.mpr ⟨L.ordinaryWithin (L.bornEdge_ordinary i b),_,
        he,Relation.ReflTransGen.refl⟩
    have hi : i ∈ L.retainedBirths (L.repairMarks offers) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hRet⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩))

end JSP960.BookJointSurvival

module

public import BookJointSurvivalPlaneDecoder
@[expose] public section

/-! Exact stream lengths and dictionary support for actual retained
witnesses. In particular the anonymous forest does not pay one full
vertex label or edge reference for every ordinary resource node. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

theorem LabelledPlane.mem_preorder_iff {α : Type*} {F : LabelledPlane α}
    (p : Option α) (x : α) :
    x ∈ F.preorder ↔ ∃ q, (x,q) ∈ F.entries p := by
  rw [← F.entries_map_fst p,List.mem_map]
  constructor
  · rintro ⟨⟨y,q⟩,h,hEq⟩
    change y = x at hEq
    exact ⟨q,hEq ▸ h⟩
  · rintro ⟨q,h⟩
    exact ⟨(x,q),h,rfl⟩

theorem BirthLog.bipartiteRoot_iff {m : ℕ} (L : BirthLog m) (e : Edge) :
    L.bipartiteParent (.inl e) = none ↔ L.resourceParent e = none := by
  rw [L.parent_is_code]
  cases h : L.birthCode e <;> simp [BirthLog.bipartiteParent,h]

theorem BirthLog.root_in_seed_or_extra {m : ℕ} (L : BirthLog m) (marks : Finset Edge)
    {e : Edge} (he : e ∈ L.asResourceForest.retain marks) (hp : L.resourceParent e = none) :
    e ∈ L.seed ∪ L.extra := by
  classical
  have hW : e ∈ within L.enrolled L.host := (Finset.mem_filter.mp he).1
  rw [← L.enrolled_partition] at hW
  rcases Finset.mem_union.mp hW with hO | hX
  · rcases Finset.mem_union.mp hO with hS | hB
    · exact Finset.mem_union_left _ hS
    · obtain ⟨⟨i,b⟩,_,heq⟩ := Finset.mem_image.mp hB
      change L.bornEdge i b = e at heq
      subst e
      change L.resourceParent (edge (L.label i) (L.parent i b)) = none at hp
      rw [L.resourceParent_birth] at hp
      simp at hp
  · exact Finset.mem_union_right _ hX

theorem BirthLog.extra_endpoint_in_initial_or_retained {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) {e : Edge} (he : e ∈ L.extra) {v : ℕ}
    (hv : v = e.1 ∨ v = e.2) :
    v ∈ L.initial ∪ ((L.retainedBirths (L.repairMarks offers)).image L.label) := by
  classical
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
  have hE : v ∈ L.enrolled := by rcases hv with rfl | rfl <;> assumption
  rcases Finset.mem_union.mp hE with hi | hj
  · exact Finset.mem_union_left _ hi
  · obtain ⟨i,_,hiv⟩ := Finset.mem_image.mp hj
    have hSup : v ∈ extraSupport L.extra := by
      apply Finset.mem_biUnion.mpr
      rcases hv with rfl | rfl <;> exact ⟨e,he,by simp⟩
    have hm := L.incidentBirthMarks_mark_locus i (hiv.symm ▸ hSup) false
    have hO := L.bornEdge_ordinary i false
    have hR : L.bornEdge i false ∈ L.asResourceForest.retain (L.repairMarks offers) := by
      apply Finset.mem_filter.mpr
      exact ⟨L.ordinaryWithin hO,_,Finset.mem_union_right _ hm,Relation.ReflTransGen.refl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,false,hR⟩,hiv⟩)

theorem BirthLog.streams_lengths {m : ℕ} (L : BirthLog m) {N R : Type*}
    (marks : Finset Edge) (born : Fin m → N) (rootRef : Edge → R)
    (F : LabelledPlane (Edge ⊕ Fin m)) (hN : F.preorder.Nodup)
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention marks).nodes ∧ L.bipartiteParent x = p) :
    let S := F.streams (L.shapeWord born rootRef)
    S.newborn.length = (L.retainedBirths marks).card ∧
    S.root.length = (roots (L.asResourceForest.retain marks) L.resourceParent).card ∧
    S.role.length ≤ F.shape.size := by
  classical
  let RPred : (Edge ⊕ Fin m) → Bool := fun x => (L.bipartiteParent x).isNone
  let BirthPred : (Edge ⊕ Fin m) → Bool := fun x => x.isRight
  let W := L.shapeWord born rootRef
  have hCounts (G : LabelledPlane (Edge ⊕ Fin m)) :
      (G.streams W).newborn.length = (G.preorder.filter BirthPred).length ∧
      (G.streams W).root.length = (G.preorder.filter RPred).length ∧
      (G.streams W).role.length ≤ G.shape.size := by
    induction G with
    | nil => simp [LabelledPlane.streams,LabelledPlane.preorder,LabelledPlane.shape,
        ShapeStreams.empty,PlaneForest.size]
    | cons x c s hc hs =>
      have hNw : (W x).newborn.length = if BirthPred x then 1 else 0 := by
        cases x with
        | inl e => cases h : L.birthCode e <;> simp [W,BirthLog.shapeWord,h,BirthPred]
        | inr i => simp [W,BirthLog.shapeWord,BirthPred]
      have hRw : (W x).root.length = if RPred x then 1 else 0 := by
        cases x with
        | inl e => cases h : L.birthCode e <;> simp [W,BirthLog.shapeWord,h,RPred,BirthLog.bipartiteParent]
        | inr i => simp [W,BirthLog.shapeWord,RPred,BirthLog.bipartiteParent]
      have hBw : (W x).role.length ≤ 1 := by
        cases x with
        | inl e => cases h : L.birthCode e <;> simp [W,BirthLog.shapeWord,h]
        | inr i => simp [W,BirthLog.shapeWord]
      simp only [LabelledPlane.streams,ShapeStreams.cat,List.length_append,
        LabelledPlane.preorder,LabelledPlane.shape,PlaneForest.size,List.filter_cons,List.filter_append]
      refine ⟨?_,?_,by omega⟩
      · rw [hNw,hc.1,hs.1]
        cases h : BirthPred x <;> simp [List.length_append,Nat.add_comm]
      · rw [hRw,hc.2.1,hs.2.1]
        cases h : RPred x <;> simp [List.length_append,Nat.add_comm]
  have hV : ∀ x, x ∈ F.preorder ↔ x ∈ (L.bipartiteRetention marks).nodes := by
    intro x
    rw [F.mem_preorder_iff none x]
    constructor
    · rintro ⟨q,hq⟩
      exact ((hT x q).mp hq).1
    · intro h
      exact ⟨L.bipartiteParent x,(hT x _).mpr ⟨h,rfl⟩⟩
  have hB : (F.preorder.filter BirthPred).toFinset =
      (L.retainedBirths marks).map birthNodeEmbedding := by
    ext x
    rw [List.mem_toFinset,List.mem_filter,hV]
    cases x <;> simp [BirthPred,BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding]
  have hR : (F.preorder.filter RPred).toFinset =
      (roots (L.asResourceForest.retain marks) L.resourceParent).map edgeNodeEmbedding := by
    ext x
    rw [List.mem_toFinset,List.mem_filter,hV]
    cases x with
    | inl e =>
      simp [RPred,BirthLog.bipartiteRetention,edgeNodeEmbedding,birthNodeEmbedding,
        roots,Option.isNone_iff_eq_none,BirthLog.bipartiteRoot_iff]
    | inr i => simp [RPred,BirthLog.bipartiteParent,edgeNodeEmbedding]
  have hcB := congrArg Finset.card hB
  have hcR := congrArg Finset.card hR
  rw [List.toFinset_card_of_nodup (hN.filter _),Finset.card_map] at hcB hcR
  exact ⟨(hCounts F).1.trans hcB,(hCounts F).2.1.trans hcR,(hCounts F).2.2⟩

end JSP960.BookJointSurvival

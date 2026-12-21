module


public import BookPrivateCavitySameMStaticPositiveActualOverlap
public import BookPrivateCavitySameMStaticPositiveDisjoint
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem edge_present_of_oriented {U : Type*} (A : V→V→Bool) (hSym : ∀ x y,A x y=A y x)
    (f : U↪V) (r : U→ℕ) (e : U×U)
    (h : let q:=orientPositiveEdge r e; A (f q.1) (f q.2)=true) :
    A (f e.1) (f e.2)=true := by
  unfold orientPositiveEdge at h
  split at h
  · exact h
  · rw [hSym]
    exact h

noncomputable def physicalPathEmbeddingEdges {L : ℕ} (f : PositivePathVertex L↪V) (a : PositivePathVertex L) :
    Finset (V×V) := (orientedPositivePathEdges a).map (positiveEdgeEmbedding f)

omit [Fintype V] [DecidableEq V] in
theorem positivePath_query_iff_actual_edge_test {L : ℕ} (A : V→V→Bool) (hSym : ∀ x y,A x y=A y x)
    (f : PositivePathVertex L↪V) (a : PositivePathVertex L) :
    positivePathEmbeddingBool A L f=positiveHostHit A (physicalPathEmbeddingEdges f a) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [positivePathEmbeddingBool,positiveHostHit,decide_eq_true_eq]
  constructor
  · intro hf e he
    let F : staticLabelledAlternatingPath A L := ⟨f,hf⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he
    exact staticLabelledAlternatingPath_adj A hSym F _ _ (orientedPositivePathEdges_member a u hu).1
  · intro h
    have hMem (i : Fin L⊕Fin (L+1)) : A (f (rawPositivePathEdge i).1) (f (rawPositivePathEdge i).2)=true := by
      let z := orientPositiveEdge (positivePathRank a) (rawPositivePathEdge i)
      have hz : z∈orientedPositivePathEdges a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have hh := h (positiveEdgeEmbedding f z) (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
      exact edge_present_of_oriented A hSym f (positivePathRank a) (rawPositivePathEdge i) hh
    exact ⟨fun i=>hMem (.inl i),fun i=>hMem (.inr i)⟩

noncomputable def physicalChordEmbeddingEdges {L : ℕ} (f : PositiveChordVertex L↪V)
    (a : PositivePathVertex L) : Finset (V×V) :=
  (orientedPositiveChordEdges (.inl a)).map (positiveEdgeEmbedding f)

theorem positiveChord_query_iff_actual_edge_test {L : ℕ} (A : V→V→Bool) (hSym : ∀ x y,A x y=A y x)
    (f : PositiveChordVertex L↪V) (a : PositivePathVertex L) :
    positiveChordEmbeddingBool A L f=positiveHostHit A (physicalChordEmbeddingEdges f a) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [positiveChordEmbeddingBool,positiveHostHit,decide_eq_true_eq]
  constructor
  · intro hf e he
    let F := positiveChordQuery_equiv_fresh A L
    let E : {f : PositiveChordVertex L↪V // positiveChordEmbeddingQuery A L f} := ⟨f,hf⟩
    have hE : staticLabelledFreshChord_embedding (F E)=f := congrArg Subtype.val (F.left_inv E)
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he
    change A (f u.1) (f u.2)=true
    rw [←hE]
    exact staticLabelledFreshChord_edge_condition hSym (F E) _ _ _ (orientedPositiveChordEdges_member (.inl a) u hu).1
  · intro h
    let a' : PositiveChordVertex L := .inl a
    have hMem (i : PositiveChordEdgeSlot L true) : A (f (rawPositiveChordEdge i).1) (f (rawPositiveChordEdge i).2)=true := by
      let z := orientPositiveEdge (positiveChordRank a') (rawPositiveChordEdge i)
      have hz : z∈orientedPositiveChordEdges a' := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have hh := h (positiveEdgeEmbedding f z) (Finset.mem_map.mpr ⟨z,hz,rfl⟩)
      exact edge_present_of_oriented A hSym f (positiveChordRank a') (rawPositiveChordEdge i) hh
    refine ⟨⟨fun i=>hMem (.inl (.inl i)),fun i=>hMem (.inl (.inr i))⟩,?_⟩
    exact ⟨hMem (.inr ⟨0,by decide⟩),hMem (.inr ⟨1,by decide⟩)⟩

end JSP960.BookPrivateCavity.SameM


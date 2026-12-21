module

public import CriticalQueryTrueResidualForestActualCanonicalDirected
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Poissonization
open scoped Classical
noncomputable section
variable {V W : Type*} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]

def forestOrderedEdgeEquiv (e : V ≃o W) : ForestCanonicalEdge V ≃ ForestCanonicalEdge W where
  toFun s := ⟨(e s.val.1,e s.val.2),e.lt_iff_lt.mpr s.property⟩
  invFun s := ⟨(e.symm s.val.1,e.symm s.val.2),e.symm.lt_iff_lt.mpr s.property⟩
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp

theorem forest_embedding_acyclic {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ↪g H) (hH : H.IsAcyclic) : G.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_path_unique] at hH ⊢
  intro v w p q
  exact SimpleGraph.Path.mapEmbedding_injective f _ _ (hH (p.mapEmbedding f) (q.mapEmbedding f))

omit [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W] in
theorem forest_relabel_isAcyclic (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) :
    G.IsAcyclic↔H.IsAcyclic :=
  ⟨forest_embedding_acyclic e.symm.toEmbedding,forest_embedding_acyclic e.toEmbedding⟩

def forestCanonicalGraphIso (e : V ≃o W) (S : Finset (ForestCanonicalEdge V)) :
    forestGraphicGraph forestCanonicalLeft forestCanonicalRight S ≃g
      forestGraphicGraph forestCanonicalLeft forestCanonicalRight (S.map (forestOrderedEdgeEquiv e).toEmbedding) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    rw [forestGraphicGraph,forestGraphicGraph,SimpleGraph.fromEdgeSet_adj,SimpleGraph.fromEdgeSet_adj]
    simp only [Set.mem_image,Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_map]
    constructor
    · rintro ⟨⟨i,⟨j,hj,rfl⟩,hi⟩,hn⟩
      change s(e j.val.1,e j.val.2)=s(e x,e y) at hi
      have hh : s(j.val.1,j.val.2)=s(x,y) := by
        rcases Sym2.eq_iff.mp hi with ⟨h1,h2⟩|⟨h1,h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective h1,e.injective h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective h1,e.injective h2⟩)
      exact ⟨⟨j,hj,hh⟩,fun he=>hn (congrArg e he)⟩
    · rintro ⟨⟨j,hj,hi⟩,hn⟩
      refine ⟨⟨forestOrderedEdgeEquiv e j,⟨j,hj,rfl⟩,?_⟩,fun h=>hn (e.injective h)⟩
      change s(e j.val.1,e j.val.2)=s(e x,e y)
      rcases Sym2.eq_iff.mp hi with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg e h1,congrArg e h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg e h1,congrArg e h2⟩)

#print axioms forestCanonicalGraphIso
end
end JSP960.CriticalQuery.Predictable

module

public import CriticalQueryTrueResidualForestEdgeBridge
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_withEdge_reachable_iff (G : SimpleGraph V) (u v x y : V) (hne : u≠v) :
    (forestWithEdge G u v).Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable y v) ∨
        (G.Reachable x v ∧ G.Reachable y u) := by
  classical
  let H := forestWithEdge G u v
  let cmp := G.connectedComponentMk
  let merge := fun z=>if cmp z=cmp v then cmp u else cmp z
  have hG : G≤H := le_sup_left
  have hEdge : H.Adj u v := (forest_withEdge_adj G u v u v).mpr (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)
  have hUV : merge u=merge v := by
    by_cases h : cmp u=cmp v
    · simp [merge,h]
    · simp [merge,h]
  have hAdj (a b : V) (h : H.Adj a b) : merge a=merge b := by
    rcases (forest_withEdge_adj G u v a b).mp h with hG'|⟨hUV',_⟩
    · have he : cmp a=cmp b := SimpleGraph.ConnectedComponent.eq.mpr hG'.reachable
      unfold merge
      rw [he]
    · rcases hUV' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hUV
      · exact hUV.symm
  have hWalk {a b : V} (w : H.Walk a b) : merge a=merge b := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hAdj _ _ h).trans ih
  constructor
  · rintro ⟨w⟩
    have hh := hWalk w
    have hGet {a b : V} (h : cmp a=cmp b) : G.Reachable a b :=
      SimpleGraph.ConnectedComponent.eq.mp h
    by_cases hx : cmp x=cmp v <;> by_cases hy : cmp y=cmp v
    · exact Or.inl (hGet (hx.trans hy.symm))
    · have hY : cmp y=cmp u := by simpa [merge,hx,hy] using hh.symm
      exact Or.inr (Or.inr ⟨hGet hx,hGet hY⟩)
    · have hX : cmp x=cmp u := by simpa [merge,hx,hy] using hh
      exact Or.inr (Or.inl ⟨hGet hX,hGet hy⟩)
    · exact Or.inl (hGet (by simpa [merge,hx,hy] using hh))
  · rintro (h|⟨h1,h2⟩|⟨h1,h2⟩)
    · exact h.mono hG
    · exact ((h1.mono hG).trans hEdge.reachable).trans (h2.mono hG).symm
    · exact ((h1.mono hG).trans hEdge.symm.reachable).trans (h2.mono hG).symm

theorem forest_two_new_edge_parallel_iff (G : SimpleGraph V) (u v x y : V)
    (hForest : G.IsAcyclic) (hne : u≠v) (hne' : x≠y)
    (huv : ¬G.Reachable u v) (hxy : ¬G.Reachable x y)
    (hDiff : s(x,y)≠s(u,v)) :
    ¬(forestWithEdge (forestWithEdge G u v) x y).IsAcyclic ↔
      s(G.connectedComponentMk x,G.connectedComponentMk y)=
        s(G.connectedComponentMk u,G.connectedComponentMk v) := by
  have hGa : ¬G.Adj u v := fun h=>huv h.reachable
  have hIa := (forest_acyclic_with_edge_iff G u v hForest hne hGa).2 huv
  have hXa : ¬(forestWithEdge G u v).Adj x y := fun h=>by
    rcases (forest_withEdge_adj G u v x y).mp h with h|h
    · exact hxy h.reachable
    · exact hDiff (Sym2.eq_iff.mpr h.1)
  rw [forest_acyclic_with_edge_iff _ x y hIa hne' hXa,not_not,forest_withEdge_reachable_iff G u v x y hne,
    Sym2.eq_iff]
  simp [hxy,SimpleGraph.ConnectedComponent.eq]

end
end JSP960.CriticalQuery.Predictable

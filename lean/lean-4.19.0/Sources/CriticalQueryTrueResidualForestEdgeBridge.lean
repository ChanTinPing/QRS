module

public import CriticalQueryTrueResidualForestReferencePoincare
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

def forestWithEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G⊔SimpleGraph.fromEdgeSet {s(u,v)}

theorem forest_withEdge_adj (G : SimpleGraph V) (u v x y : V) :
    (forestWithEdge G u v).Adj x y ↔
      G.Adj x y ∨ ((x=u ∧ y=v) ∨ (x=v ∧ y=u)) ∧ x≠y := by
  rw [forestWithEdge,SimpleGraph.sup_adj,SimpleGraph.fromEdgeSet_adj,Set.mem_singleton_iff,Sym2.eq_iff]

theorem forest_withEdge_remove (G : SimpleGraph V) (u v : V) (huv : ¬G.Adj u v) :
    forestWithEdge G u v\SimpleGraph.fromEdgeSet {s(u,v)}=G := by
  ext x y
  change (G.Adj x y ∨ (SimpleGraph.fromEdgeSet {s(u,v)}).Adj x y) ∧
    ¬(SimpleGraph.fromEdgeSet {s(u,v)}).Adj x y ↔ G.Adj x y
  simp only [or_and_right,and_not_self,or_false]
  constructor
  · exact fun h=>h.1
  · intro hG
    refine ⟨hG,?_⟩
    intro h
    rcases Sym2.eq_iff.mp h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact huv hG
    · exact huv hG.symm

theorem forest_acyclic_with_edge_iff (G : SimpleGraph V) (u v : V)
    (hG : G.IsAcyclic) (hne : u≠v) (hna : ¬G.Adj u v) :
    (forestWithEdge G u v).IsAcyclic ↔ ¬G.Reachable u v := by
  let H := forestWithEdge G u v
  have hAdj : H.Adj u v := (forest_withEdge_adj G u v u v).mpr (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)
  have hDel := forest_withEdge_remove G u v hna
  have hB : H.IsBridge s(u,v) ↔ ¬G.Reachable u v := by
    rw [SimpleGraph.isBridge_iff]
    change H.Adj u v ∧ ¬(forestWithEdge G u v\SimpleGraph.fromEdgeSet {s(u,v)}).Reachable u v ↔ _
    rw [hDel]
    simp [hAdj]
  constructor
  · intro h
    exact hB.mp ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h) hAdj)
  · intro h x w hc
    have hBr := hB.mpr h
    have hNot : s(u,v)∉w.edges := (SimpleGraph.isBridge_iff_adj_and_forall_cycle_not_mem.mp hBr).2 w hc
    have hSub : ∀ e∈w.edges,e∈G.edgeSet := by
      refine Sym2.ind (fun a b=>?_ )
      intro he
      have hE := w.edges_subset_edgeSet he
      have hNot' : s(a,b)≠s(u,v) := fun heq=>hNot (heq ▸ he)
      rw [SimpleGraph.mem_edgeSet] at hE ⊢
      exact ((forest_withEdge_adj G u v a b).mp hE).resolve_right (fun h=>hNot' (Sym2.eq_iff.mpr h.1))
    exact hG (w.transfer G hSub) (hc.transfer hSub)

end
end JSP960.CriticalQuery.Predictable

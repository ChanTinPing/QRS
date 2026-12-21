module

public import BookPrivateCavityWheelTraceBridge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section

namespace JSP960.BookPrivateCavity
open scoped BigOperators
open SimpleGraph SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

theorem walk_edges_cut {a b : V} (p : G.Walk a b) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ (v w : V) (_ : G.Adj v w) (c : G.Walk a v) (d : G.Walk w b),
      e = s(v,w) ∧ p.edges = c.edges ++ [e] ++ d.edges := by
  induction p with
  | nil => simp at he
  | @cons a z b h p ih =>
    rw [edges_cons] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨a,z,h,Walk.nil,p,rfl,by simp [edges_cons]⟩
    · obtain ⟨u,v,hv,c,d,heq,hcut⟩ := ih he
      exact ⟨u,v,hv,Walk.cons h c,d,heq,by simp [edges_cons,hcut]⟩

theorem acyclic_closed_edge_occurs_twice [DecidableEq V] (hA : G.IsAcyclic)
    {a : V} (p : G.Walk a a) {e : Sym2 V} (he : e ∈ p.edges) :
    2 ≤ p.edges.count e := by
  obtain ⟨v,w,hvw,c,d,rfl,hcut⟩ := walk_edges_cut p he
  have hBridge := (isAcyclic_iff_forall_adj_isBridge.mp hA) hvw
  have hm := (isBridge_iff_forall_walk_mem_edges.mp hBridge) (d.append c).reverse
  rw [edges_reverse, List.mem_reverse, edges_append, List.mem_append] at hm
  have hn : 1 ≤ d.edges.count s(v,w) + c.edges.count s(v,w) := by
    rcases hm with hd | hc
    · have := List.count_pos_iff.mpr hd
      omega
    · have := List.count_pos_iff.mpr hc
      omega
  rw [hcut, List.count_append,List.count_append]
  simp only [List.count_singleton_self]
  omega

theorem acyclic_support_size [Fintype V] [DecidableEq V] [Fintype G.edgeSet]
    (hA : G.IsAcyclic) {a : V} (p : G.Walk a a)
    (hvertices : ∀ v, v ∈ p.support)
    (hedges : ∀ e ∈ G.edgeFinset, e ∈ p.edges) :
    Fintype.card V ≤ p.length / 2 + 1 := by
  have hConn : G.Connected := by
    let : Nonempty V := ⟨a⟩
    apply Connected.mk
    intro u v
    exact ((p.takeUntil u (hvertices u)).reverse.append (p.takeUntil v (hvertices v))).reachable
  have hCard := IsTree.card_edgeFinset ⟨hConn,hA⟩
  have hEq : p.edges.toFinset = G.edgeFinset := by
    ext e
    exact ⟨fun h => mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp h)),
      fun h => List.mem_toFinset.mpr (hedges e h)⟩
  have hTwice : 2 * G.edgeFinset.card ≤ p.length := by
    calc
      _ = ∑ _e ∈ G.edgeFinset, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ G.edgeFinset, p.edges.count e :=
        Finset.sum_le_sum (fun e he => acyclic_closed_edge_occurs_twice hA p (hedges e he))
      _ = _ := by rw [← hEq,List.sum_toFinset_count_eq_length,length_edges]
  omega

end JSP960.BookPrivateCavity


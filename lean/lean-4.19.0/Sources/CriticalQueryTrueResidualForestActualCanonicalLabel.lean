module

public import CriticalQueryTrueResidualForestActualRemainderTV
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev ForestCanonicalEdge (V : Type*) [LinearOrder V] := {e : V×V // e.1<e.2}
def forestCanonicalLeft (e : ForestCanonicalEdge V) : V := e.val.1
def forestCanonicalRight (e : ForestCanonicalEdge V) : V := e.val.2

omit [Fintype V] in
theorem forest_canonical_edge_injective :
    Function.Injective (fun e : ForestCanonicalEdge V=>s(forestCanonicalLeft e,forestCanonicalRight e)) := by
  intro e j h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext h₁ h₂)
  · have he := e.property
    have hj := j.property
    change e.val.1=j.val.2 at h₁
    change e.val.2=j.val.1 at h₂
    rw [h₁,h₂] at he
    exact False.elim ((not_lt_of_ge hj.le) he)

def forestCanonicalEdgeSet (G : SimpleGraph V) : Finset (ForestCanonicalEdge V) :=
  univ.filter (fun e=>G.Adj (forestCanonicalLeft e) (forestCanonicalRight e))

theorem forest_canonical_graph_edgeSet (G : SimpleGraph V) :
    forestGraphicGraph forestCanonicalLeft forestCanonicalRight (forestCanonicalEdgeSet G)=G := by
  ext x y
  rw [forestGraphicGraph,SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e,he,hm⟩,_⟩
    have ha := (mem_filter.mp he).2
    rcases Sym2.eq_iff.mp hm with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [h₁,h₂] at ha
    · rw [h₁,h₂] at ha
      exact ha.symm
  · intro h
    have hne := h.ne
    refine ⟨?_,hne⟩
    rcases lt_or_gt_of_ne hne with hl|hl
    · refine ⟨⟨(x,y),hl⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · refine ⟨⟨(y,x),hl⟩,mem_filter.mpr ⟨mem_univ _,h.symm⟩,?_⟩
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)

theorem forest_canonical_edgeSet_graph (S : Finset (ForestCanonicalEdge V)) :
    forestCanonicalEdgeSet (forestGraphicGraph forestCanonicalLeft forestCanonicalRight S)=S := by
  ext e
  change e∈univ.filter _ ↔ e∈S
  constructor
  · intro h
    by_contra hn
    exact forest_graphic_unselected_not_adj forestCanonicalLeft forestCanonicalRight
      forest_canonical_edge_injective S e hn (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_univ _,(SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨e,h,rfl⟩,?_⟩⟩
    exact e.property.ne

def forestCanonicalRetainedDecode {X : Type*} (R : Finset X) (G : SimpleGraph X) :
    ForestPhysicalRetained R G (fun A : SimpleGraph V=>A.IsAcyclic) →
      FeasibleEdgeState (ForestCanonicalEdge V) (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight) :=
  fun w=>⟨forestCanonicalEdgeSet (G.comap w.val),by
    unfold forestGraphicFeasible
    rw [forest_canonical_graph_edgeSet]
    exact w.property.2.2⟩

theorem forest_canonical_retained_decode_iff {X : Type*} (R : Finset X) (G : SimpleGraph X)
    (w : ForestPhysicalRetained R G (fun A : SimpleGraph V=>A.IsAcyclic))
    (x : FeasibleEdgeState (ForestCanonicalEdge V) (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight)) :
    forestCanonicalRetainedDecode R G w=x ↔ G.comap w.val=forestGraphicGraph
      forestCanonicalLeft forestCanonicalRight x.val := by
  constructor
  · intro h
    rw [←h]
    exact (forest_canonical_graph_edgeSet _).symm
  · intro h
    apply Subtype.ext
    change forestCanonicalEdgeSet (G.comap w.val)=x.val
    rw [h,forest_canonical_edgeSet_graph]

#print axioms forest_canonical_retained_decode_iff
end
end JSP960.CriticalQuery.Predictable

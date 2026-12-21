module

public import CriticalQueryTrueResidualForestActualExteriorFiberChart
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem forest_edit_exterior_adjacency_eq (a b : E→V) (S T : Finset E) (u v : V)
    (hu : u∉forestEditRegion a b S T) (hv : v∉forestEditRegion a b S T)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S)
    (hNe : ∀ i,a i≠b i) :
    (forestGraphicGraph a b S).Adj u v ↔ (forestGraphicGraph a b T).Adj u v := by
  have h (A : Finset E) (e : E) (he : e∉A)
      (hU : u∉forestEditRegion a b A (insert e A)) (hV : v∉forestEditRegion a b A (insert e A)) :
      (forestGraphicGraph a b A).Adj u v ↔ (forestGraphicGraph a b (insert e A)).Adj u v := by
    rw [forest_edit_region_insert a b A e he (hNe e)] at hU hV
    rw [forest_graphic_insert_decidable,forest_withEdge_adj]
    constructor
    · exact Or.inl
    · rintro (h|⟨h,_⟩)
      · exact h
      · rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact (hU (Or.inl SimpleGraph.Reachable.rfl)).elim
        · exact (hU (Or.inr SimpleGraph.Reachable.rfl)).elim
  rcases hNear with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · exact h S e he hu hv
  · rw [forest_edit_region_symmetric] at hu hv
    exact (h T e he hu hv).symm

theorem forest_edit_inside_outside_charts {P Q : Type*} (a b : E→V) (S T : Finset E)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S) (hNe : ∀ i,a i≠b i)
    (chart : P⊕Q ≃ V)
    (hout : ∀ j : Q,chart (.inr j)∉forestEditRegion a b S T)
    (hin : ∀ i : P,chart (.inl i)∈forestEditRegion a b S T) :
    (∀ i j : Q,((forestGraphicGraph a b S).comap chart).Adj (.inr i) (.inr j) ↔
      ((forestGraphicGraph a b T).comap chart).Adj (.inr i) (.inr j)) ∧
    (∀ (i : P) (j : Q),¬((forestGraphicGraph a b S).comap chart).Adj (.inl i) (.inr j)) ∧
    (∀ (i : P) (j : Q),¬((forestGraphicGraph a b T).comap chart).Adj (.inl i) (.inr j)) := by
  exact ⟨fun i j=>forest_edit_exterior_adjacency_eq a b S T _ _ (hout i) (hout j) hNear hNe,
    fun i j=>(forest_edit_region_no_cross a b S T _ _ (hin i) (hout j) hNear hNe).1,
    fun i j=>(forest_edit_region_no_cross a b S T _ _ (hin i) (hout j) hNear hNe).2⟩

end
end JSP960.CriticalQuery.Predictable


module

public import CriticalQueryTrueResidualForestEdgeParallel
public import CriticalQueryTrueResidualForestRankTwoChart
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V : Type*}

def forestGraphicGraph (a b : E→V) (S : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((fun i=>s(a i,b i)) '' (↑S : Set E))

def forestGraphicFeasible (a b : E→V) (S : Finset E) : Prop :=
  (forestGraphicGraph a b S).IsAcyclic

theorem forest_graphic_empty (a b : E→V) : forestGraphicFeasible a b ∅ := by
  simp [forestGraphicFeasible,forestGraphicGraph]

theorem forest_graphic_monotone (a b : E→V) {S T : Finset E} (h : S⊆T) :
    forestGraphicGraph a b S≤forestGraphicGraph a b T := by
  intro x y hAdj
  have hh := (SimpleGraph.fromEdgeSet_adj _).mp hAdj
  obtain ⟨⟨i,hi,he⟩,hne⟩ := hh
  exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨i,h hi,he⟩,hne⟩

theorem forest_graphic_down_closed (a b : E→V) (S T : Finset E) (h : T⊆S) :
    forestGraphicFeasible a b S→forestGraphicFeasible a b T := by
  intro hF x w hW
  exact hF (w.mapLe (forest_graphic_monotone a b h)) (hW.mapLe _)

theorem forest_graphic_insert (a b : E→V) (S : Finset E) (i : E) :
    forestGraphicGraph a b (insert i S)=forestWithEdge (forestGraphicGraph a b S) (a i) (b i) := by
  classical
  ext x y
  rw [forestWithEdge,SimpleGraph.sup_adj]
  simp only [forestGraphicGraph,SimpleGraph.fromEdgeSet_adj,Set.mem_image,
    Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j,hj,hE⟩,hXY⟩
    rcases hj with rfl|hj
    · exact Or.inr ⟨hE.symm,hXY⟩
    · exact Or.inl ⟨⟨j,hj,hE⟩,hXY⟩
  · rintro (⟨⟨j,hj,hE⟩,hXY⟩|⟨hE,hXY⟩)
    · exact ⟨⟨j,Or.inr hj,hE⟩,hXY⟩
    · exact ⟨⟨i,Or.inl rfl,hE.symm⟩,hXY⟩

theorem forest_graphic_unselected_not_adj (a b : E→V)
    (hI : Function.Injective (fun i=>s(a i,b i)))
    (S : Finset E) (i : E) (hi : i∉S) : ¬(forestGraphicGraph a b S).Adj (a i) (b i) := by
  intro h
  have hh := (SimpleGraph.fromEdgeSet_adj _).mp h
  obtain ⟨⟨e,he,hEq⟩,_⟩ := hh
  exact hi (hI hEq ▸ he)

theorem forest_graphic_same_component_edge_pair
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (S : Finset E) (hF : forestGraphicFeasible a b S)
    (i j : E) (hi : i∉S) (hj : j∉S) (hne : i≠j)
    (hiS : forestGraphicFeasible a b (insert i S)) (hjS : forestGraphicFeasible a b (insert j S)) :
    let cmp := (forestGraphicGraph a b S).connectedComponentMk
    forestGraphicFeasible a b (insert j (insert i S)) ↔
      s(cmp (a i),cmp (b i))≠s(cmp (a j),cmp (b j)) := by
  let G := forestGraphicGraph a b S
  have hiR : ¬G.Reachable (a i) (b i) := by
    unfold forestGraphicFeasible at hiS
    rw [forest_graphic_insert] at hiS
    exact (forest_acyclic_with_edge_iff G (a i) (b i) hF (hNe i) (forest_graphic_unselected_not_adj a b hI S i hi)).mp hiS
  have hjR : ¬G.Reachable (a j) (b j) := by
    unfold forestGraphicFeasible at hjS
    rw [forest_graphic_insert] at hjS
    exact (forest_acyclic_with_edge_iff G (a j) (b j) hF (hNe j) (forest_graphic_unselected_not_adj a b hI S j hj)).mp hjS
  have hD : s(a j,b j)≠s(a i,b i) := fun h=>hne (hI h.symm)
  have hEq := forest_two_new_edge_parallel_iff G (a i) (b i) (a j) (b j) hF (hNe i) (hNe j) hiR hjR hD
  dsimp only
  unfold forestGraphicFeasible
  rw [forest_graphic_insert,forest_graphic_insert]
  have h := not_congr hEq
  simp only [not_not] at h
  exact h.trans ⟨Ne.symm,Ne.symm⟩

end
end JSP960.CriticalQuery.Predictable

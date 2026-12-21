module

public import CriticalQueryTrueResidualForestActualBothShapeGeometry
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V]

theorem forest_withEdge_degree_increase (G : SimpleGraph V) (a b x : V) :
    (forestWithEdge G a b).degree x≤G.degree x+1 := by
  by_cases hx : x=a
  · subst x
    have hsub : (forestWithEdge G a b).neighborFinset a⊆insert b (G.neighborFinset a) := by
      intro y hy
      rw [mem_neighborFinset,forest_withEdge_adj] at hy
      rcases hy with h|⟨h,_⟩
      · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr h)
      · rcases h with ⟨_,rfl⟩|⟨hab,hay⟩
        · exact mem_insert_self _ _
        · rw [←hab,←hay]
          exact mem_insert_self _ _
    rw [←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree]
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · have hsub : (forestWithEdge G a b).neighborFinset x⊆insert a (G.neighborFinset x) := by
      intro y hy
      rw [mem_neighborFinset,forest_withEdge_adj] at hy
      rcases hy with h|⟨h,_⟩
      · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr h)
      · rcases h with ⟨he,_⟩|⟨_,rfl⟩
        · exact (hx he).elim
        · exact mem_insert_self _ _
    rw [←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree]
    exact (card_le_card hsub).trans (card_insert_le _ _)

theorem forest_edit_width_from_source (a b : E→V) (S T : Finset E)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S)
    (d : ℕ) (hD : ∀ x,(forestGraphicGraph a b S).degree x≤d)
    (W : Finset E) (hW : W=S ∨ W=T) :
    ∀ x,(forestGraphicGraph a b W).degree x≤d+1 := by
  intro x
  rcases hW with hW|hW
  · subst W
    exact (hD x).trans (Nat.le_succ _)
  · subst W
    rcases hNear with ⟨e,_,rfl⟩|⟨e,_,he⟩
    · rw [forest_graphic_insert]
      exact (forest_withEdge_degree_increase _ _ _ _).trans (Nat.succ_le_succ (hD x))
    · have hSub : T⊆S := he ▸ subset_insert _ _
      have h := forest_graphic_monotone a b hSub
      have hdeg := forest_chart_degree_mono (forestGraphicGraph a b T) (forestGraphicGraph a b S)
        (Function.Embedding.refl V) (fun _ _ hh=>h hh) x
      exact (hdeg.trans (hD x)).trans (Nat.le_succ _)

#print axioms forest_edit_width_from_source
end
end JSP960.CriticalQuery.Predictable


module

public import CriticalQueryTrueResidualForestActualEditDegree
public import CriticalQueryTrueResidualForestActualCubicRoot
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype V] [DecidableEq V]

/-- The source component cap suffices for every real edit footprint.
In particular deletions do not require a second component estimate. -/
theorem forest_edit_region_from_source_components
    (a b : E→V) (S T : Finset E) (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S)
    (hNe : ∀ i,a i≠b i) (m : ℕ)
    (hm : ∀ v,(forestComponentVertices ((forestGraphicGraph a b S).connectedComponentMk v)).card≤m) :
    (forestEditRegion a b S T).card≤2*m := by
  have hBack : ∃ e,∀ x,x∈forestEditRegion a b S T ↔ (forestGraphicGraph a b S).Reachable x (a e) ∨
      (forestGraphicGraph a b S).Reachable x (b e) := by
    rcases hNear with ⟨e,he,rfl⟩|⟨e,he,hr⟩
    · exact ⟨e,forest_edit_region_insert a b S e he (hNe e)⟩
    · have hi : e∈S := by rw [hr]; simp
      have hT : T=S.erase e := by rw [hr,erase_insert he]
      rw [hT]
      exact ⟨e,forest_edit_region_death a b S e hi (hNe e)⟩
  obtain ⟨e,he⟩ := hBack
  let A := forestComponentVertices ((forestGraphicGraph a b S).connectedComponentMk (a e))
  let B := forestComponentVertices ((forestGraphicGraph a b S).connectedComponentMk (b e))
  have hUnion : forestEditRegion a b S T=A∪B := by
    ext x
    rw [he,mem_union]
    unfold A B forestComponentVertices
    simp only [mem_filter,mem_univ,true_and,ConnectedComponent.mem_supp_iff]
    exact or_congr (ConnectedComponent.eq.symm) (ConnectedComponent.eq.symm)
  rw [hUnion]
  exact (card_union_le _ _).trans (by have h₁ := hm (a e); have h₂ := hm (b e); change A.card≤m at h₁; change B.card≤m at h₂; omega)

#print axioms forest_edit_region_from_source_components
end
end JSP960.CriticalQuery.Predictable

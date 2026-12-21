module

public import CriticalQueryTrueResidualForestActualAcyclicShape
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq E]

abbrev ForestEditInside (a b : E→V) (S T : Finset E) :=
  {v : V // v∈forestEditRegion a b S T}
abbrev ForestEditOutside (a b : E→V) (S T : Finset E) :=
  {v : V // v∉forestEditRegion a b S T}

def forestEditAllLabels (a b : E→V) (S T : Finset E) (t : ForestShape)
    (f : ForestPosition t ≃ ForestEditInside a b S T) :
    ForestPosition t⊕ForestEditOutside a b S T ≃ V :=
  (Equiv.sumCongr f (Equiv.refl _)).trans (Equiv.sumCompl (·∈forestEditRegion a b S T))

omit [DecidableEq E] in
theorem forest_edit_chart_exact_outside (a b : E→V) (S T : Finset E) (t : ForestShape)
    (f : ForestPosition t ≃ ForestEditInside a b S T) (v : V) :
    v∉forestEditRegion a b S T ↔ ∃ j : ForestEditOutside a b S T,forestEditAllLabels a b S T t f (.inr j)=v :=
  ⟨fun h=>⟨⟨v,h⟩,rfl⟩,fun ⟨j,h⟩=>h ▸ j.property⟩

omit [DecidableEq E] in
theorem forest_edit_chart_actual_shape (a b : E→V) (S T W : Finset E)
    (hW : forestGraphicFeasible a b W) :
    ∃ (t : ForestShape) (f : ForestPosition t ≃ ForestEditInside a b S T),
      ∀ i j, ((forestGraphicGraph a b W).comap (forestEditAllLabels a b S T t f)).Adj (.inl i) (.inl j) ↔
        (forestShapeGraph t).Adj i j := by
  let G := forestGraphicGraph a b W
  let H := G.induce (fun v=>v∈forestEditRegion a b S T)
  let φ : H →g G := ⟨Subtype.val,fun h=>h⟩
  have hF : H.IsAcyclic := fun _ p hp=>hW (p.map φ) (hp.map Subtype.val_injective)
  obtain ⟨t,f,hf⟩:=forest_acyclic_exists_shape H hF
  exact ⟨t,f,fun i j=>(hf i j).symm⟩

/-- Both charts use the same set of physically untouched labeled
vertices. In particular the two local forest sizes are identical. -/
theorem forest_edit_two_charts (a b : E→V) (S T : Finset E)
    (hS : forestGraphicFeasible a b S) (hT : forestGraphicFeasible a b T)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S) (hNe : ∀ i,a i≠b i) :
    ∃ (t₁ t₂ : ForestShape) (e₁ : ForestPosition t₁ ≃ ForestEditInside a b S T)
      (e₂ : ForestPosition t₂ ≃ ForestEditInside a b S T),
      let f₁ := forestEditAllLabels a b S T t₁ e₁
      let f₂ := forestEditAllLabels a b S T t₂ e₂
      let S₁ := (forestGraphicGraph a b S).comap f₁
      let S₂ := (forestGraphicGraph a b T).comap f₂
      (∀ i j,S₁.Adj (.inl i) (.inl j) ↔ (forestShapeGraph t₁).Adj i j) ∧
      (∀ i j,S₂.Adj (.inl i) (.inl j) ↔ (forestShapeGraph t₂).Adj i j) ∧
      (∀ i j,S₁.Adj (.inr i) (.inr j) ↔ S₂.Adj (.inr i) (.inr j)) ∧
      (∀ i j,¬S₁.Adj (.inl i) (.inr j)) ∧
      (∀ i j,¬S₂.Adj (.inl i) (.inr j)) ∧ t₁.mass=t₂.mass := by
  obtain ⟨t₁,e₁,h₁⟩:=forest_edit_chart_actual_shape a b S T S hS
  obtain ⟨t₂,e₂,h₂⟩:=forest_edit_chart_actual_shape a b S T T hT
  refine ⟨t₁,t₂,e₁,e₂,h₁,h₂,?_,?_,?_,?_⟩
  · intro i j
    exact forest_edit_exterior_adjacency_eq a b S T i.val j.val i.property j.property hNear hNe
  · intro i j
    exact (forest_edit_region_no_cross a b S T (e₁ i).val j.val (e₁ i).property j.property hNear hNe).1
  · intro i j
    exact (forest_edit_region_no_cross a b S T (e₂ i).val j.val (e₂ i).property j.property hNear hNe).2
  · rw [←forest_position_card t₁,←forest_position_card t₂]
    exact Fintype.card_congr (e₁.trans e₂.symm)

end
end JSP960.CriticalQuery.Predictable


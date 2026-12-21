module

public import CriticalQueryTrueResidualForestActualChordShapeRange
public import CriticalQueryTrueResidualForestActualLocalVarianceBudget
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- A single physically controlled size cap and two sampled-degree
caps suffice for every forest chart involved in a genuine edit. -/
theorem forest_actual_edit_both_shape_geometry (a b : E→V) (S T W : Finset E)
    (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S) (hNe : ∀ i,a i≠b i)
    (hW : W=S ∨ W=T) (d K : ℕ)
    (hD : ∀ x,(forestGraphicGraph a b W).degree x≤d)
    (hK : (forestEditRegion a b S T).card≤K)
    (t : ForestShape) (f : ForestPosition t ≃ ForestEditInside a b S T)
    (hAdjacent : ∀ i j,forestPosAdj t i j ↔ (forestGraphicGraph a b W).Adj (f i).val (f j).val) :
    t.maxWidth≤max 2 d ∧ 0<t.mass ∧ t.mass≤K := by
  have hCard : t.mass=(forestEditRegion a b S T).card := by
    rw [←forest_position_card, Fintype.card_congr f]
    exact Fintype.card_coe _
  obtain ⟨u,_,_⟩ := forest_edit_region_old_has_two_roots a b S T hNear hNe
  have hMP : 0<t.mass := hCard.symm ▸ card_pos.mpr ⟨u.val,u.property⟩
  refine ⟨?_,hMP,hCard.le.trans hK⟩
  rcases hW with hW|hW
  · subst W
    exact forest_edit_actual_shape_max_width a b S T hNear hNe t f hAdjacent d hD
  · subst W
    have hre : forestEditRegion a b S T=forestEditRegion a b T S :=
      forest_edit_region_symmetric a b S T
    let e : ForestEditInside a b S T ≃ ForestEditInside a b T S :=
      Equiv.subtypeEquivRight (fun x=>by rw [hre])
    apply forest_edit_actual_shape_max_width a b T S hNear.symm hNe t (f.trans e) _ d hD
    exact hAdjacent

end
end JSP960.CriticalQuery.Predictable


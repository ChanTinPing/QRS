module

public import CriticalQueryTrueResidualForestActualEditEdgeCount
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def forestEditExteriorGraph (a b : E→V) (S T : Finset E) : SimpleGraph (ForestEditOutside a b S T) :=
  (forestGraphicGraph a b S).comap Subtype.val

omit [Fintype E] in
theorem forest_edit_chart_edge_counts
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i))) (hNe : ∀ i,a i≠b i)
    (S T : Finset E) (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S)
    (t₁ t₂ : ForestShape) (e₁ : ForestPosition t₁ ≃ ForestEditInside a b S T)
    (e₂ : ForestPosition t₂ ≃ ForestEditInside a b S T)
    (h₁ : ∀ i j,(forestGraphicGraph a b S).Adj (e₁ i).val (e₁ j).val ↔ forestPosAdj t₁ i j)
    (h₂ : ∀ i j,(forestGraphicGraph a b T).Adj (e₂ i).val (e₂ j).val ↔ forestPosAdj t₂ i j) :
    let k := Nat.card (forestEditExteriorGraph a b S T).edgeSet
    S.card=t₁.edges+k ∧ T.card=t₂.edges+k ∧ |(t₂.edges:ℝ)-t₁.edges|≤1 := by
  classical
  let B := forestEditExteriorGraph a b S T
  let f₁ := forestEditAllLabels a b S T t₁ e₁
  let f₂ := forestEditAllLabels a b S T t₂ e₂
  have hs := forest_chart_edge_count (forestGraphicGraph a b S) f₁ (forestShapeGraph t₁) B h₁
    (fun _ _=>Iff.rfl)
    (fun i j=>(forest_edit_region_no_cross a b S T _ _ (e₁ i).property j.property hNear hNe).1)
  have ht := forest_chart_edge_count (forestGraphicGraph a b T) f₂ (forestShapeGraph t₂) B h₂
    (fun i j=>(forest_edit_exterior_adjacency_eq a b S T i.val j.val i.property j.property hNear hNe).symm)
    (fun i j=>(forest_edit_region_no_cross a b S T _ _ (e₂ i).property j.property hNear hNe).2)
  rw [forest_graphic_edgefinset_card a b hI hNe,Nat.card_eq_fintype_card,←edgeFinset_card,forest_shape_edge_card] at hs ht
  refine ⟨hs,ht,?_⟩
  have h (u v : ℕ) (h : u=v+1) : |(u:ℝ)-v|≤1 := by
    have he : (u:ℝ)=(v:ℝ)+1 := by exact_mod_cast h
    rw [he]
    norm_num
  rcases hNear with hB|hB
  · exact h _ _ (by have he:=edge_birth_size hB; omega)
  · rw [abs_sub_comm]
    exact h _ _ (by have he:=edge_birth_size hB; omega)

omit [Fintype V] [DecidableEq V] in
theorem forest_reference_mass_common_const
    (a b : E→V) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (x y : FeasibleEdgeState E (forestGraphicFeasible a b)) (k e₁ e₂ : ℕ)
    (hx : x.val.card=e₁+k) (hy : y.val.card=e₂+k) :
    let lmb := p/(1-p)
    let C := lmb^k/edgeLawNorm (forestGraphicFeasible a b) lmb
    let q := edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1
    0<C ∧ q.mass x=C*lmb^e₁ ∧ q.mass y=C*lmb^e₂ := by
  let lmb := p/(1-p)
  have hl : 0<lmb := div_pos hp (sub_pos.mpr hp1)
  have h0 := edge_law_norm_pos _ (forest_graphic_empty a b) lmb hl.le
  refine ⟨div_pos (pow_pos hl _) h0,?_,?_⟩
  · change lmb^x.val.card/edgeLawNorm _ lmb=_
    rw [hx,pow_add]
    ring
  · change lmb^y.val.card/edgeLawNorm _ lmb=_
    rw [hy,pow_add]
    ring

end
end JSP960.CriticalQuery.Predictable


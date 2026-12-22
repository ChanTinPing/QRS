module

public import CriticalQueryTrueResidualForestActualCanonicalLabel
public import CriticalQueryTrueResidualForestActualEditEdgeCount
public import CriticalQueryTrueResidualForestActualSparseBill
public import CriticalQueryTrueResidualForestActualOriginalDensityClip
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem forest_canonical_edge_card_bound (G : SimpleGraph V) (hG : G.IsAcyclic) :
    (forestCanonicalEdgeSet G).card≤Fintype.card V := by
  obtain ⟨t,f,hf⟩ := forest_acyclic_exists_shape G hG
  let iso : forestShapeGraph t ≃g G := ⟨f,fun {x y}=> (hf x y).symm⟩
  have h1 : Nat.card (forestShapeGraph t).edgeSet=Nat.card G.edgeSet :=
    Nat.card_congr iso.mapEdgeSet
  have h2 : Nat.card (forestShapeGraph t).edgeSet=t.edges := by
    rw [Nat.card_eq_fintype_card,←edgeFinset_card,forest_shape_edge_card]
  have h3 : t.mass=Fintype.card V := (forest_position_card t).symm.trans (Fintype.card_congr f)
  have h4 := forest_graphic_edgefinset_card forestCanonicalLeft forestCanonicalRight
    forest_canonical_edge_injective (fun i=>i.property.ne) (forestCanonicalEdgeSet G)
  rw [forest_canonical_graph_edgeSet] at h4
  rw [←h4,←h1,h2,←h3]
  exact t.edges_le_mass

abbrev CanonicalForestState (V : Type*) [LinearOrder V] [Fintype V] :=
  FeasibleEdgeState (ForestCanonicalEdge V) (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight)

theorem forest_canonical_state_card_bound (x : CanonicalForestState V) :
    x.val.card≤Fintype.card V := by
  have h := forest_canonical_edge_card_bound _ x.property
  rwa [forest_canonical_edgeSet_graph] at h

/-- Bad edits are paid by one original physical source event and its
signed density squared; there is no multiplication by the number of
shapes, endpoints or possible frozen tapes. -/
theorem forest_canonical_bad_rate (p r δ : ℝ) (x : CanonicalForestState V)
    (hp : 0≤p) (hp1 : p≤1)
    (hr : (Fintype.card V:ℝ)≤r) (hSparse : p*(Fintype.card V:ℝ)≤2)
    (hδ : 0≤δ) (B : Prop) (good : CanonicalForestState V→Prop)
    (hGood : ∀ y : CanonicalForestState V,0<edgeHeatBathRate p x.val y.val→¬B→δ≤1/2 → good y) :
    (∑ y,edgeHeatBathRate p x.val y.val*(if good y then (0:ℝ) else 1))≤
      3*r*((if B then 1 else 0)+4*δ^2) := by
  let bad := B ∨ 1/2<δ
  have hBound : ∑ y : CanonicalForestState V,edgeHeatBathRate p x.val y.val≤3*r := by
    have hE := forest_candidates_card_le_square (V:=V) forestCanonicalLeft forestCanonicalRight
      forest_canonical_edge_injective
    have hEr : (Fintype.card (ForestCanonicalEdge V):ℝ)≤(Fintype.card V:ℝ)^2 := by exact_mod_cast hE
    have hXE : (x.val.card:ℝ)≤(Fintype.card V:ℝ) := by exact_mod_cast forest_canonical_state_card_bound x
    have hA := forest_heatbath_total_rate _ p hp hp1 x
    have h1 := mul_le_mul_of_nonneg_left hEr hp
    have h2 := mul_le_mul_of_nonneg_left hSparse (show 0≤(Fintype.card V:ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hXE (sub_nonneg.mpr hp1)
    have h4 := mul_nonneg hp (Nat.cast_nonneg (Fintype.card V) : (0:ℝ)≤(Fintype.card V:ℝ))
    nlinarith only [hA,h1,h2,h3,h4,hr]
  refine le_trans ?_ (original_density_bad_rate_pointwise δ (3*r) _ B hδ
    (by have hr0 : 0≤r := (Nat.cast_nonneg (Fintype.card V)).trans hr; positivity) hBound)
  by_cases hBad : bad
  · rw [ite_eq_left hBad]
    apply sum_le_sum
    intro y _
    have hR := edge_heat_bath_rate_nonneg p hp hp1 x.val y.val
    split <;> linarith only [hR]
  · rw [ite_eq_right hBad]
    apply sum_nonpos
    intro y _
    have hR := edge_heat_bath_rate_nonneg p hp hp1 x.val y.val
    by_cases hh : 0<edgeHeatBathRate p x.val y.val
    · obtain hg := hGood y hh (fun h=>hBad (Or.inl h)) (le_of_not_gt (fun h=>hBad (Or.inr h)))
      simp [hg]
    · have hz : edgeHeatBathRate p x.val y.val=0 := le_antisymm (le_of_not_gt hh) hR
      simp [hz]

#print axioms forest_canonical_bad_rate
end
end JSP960.CriticalQuery.Predictable

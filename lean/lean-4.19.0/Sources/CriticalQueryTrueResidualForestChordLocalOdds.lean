module

public import CriticalQueryTrueResidualForestChordForestMomentRelative
public import CriticalQueryTrueResidualForestChordOdds
public import CriticalQueryTrueResidualForestChordCard
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

lemma forest_whole_scale_mass_edges (N D : ℝ) (t : ForestShape) :
    forestWholeScale N D t = N^(t.mass-t.edges)*D^t.edges := by
  have h : t.mass-t.edges=t.width := by
    unfold ForestShape.edges
    have hh := t.width_le_mass
    omega
  rw [h,forestWholeScale]

/-- Two physical forest embedding counts in the very same hole host. The
`choose(k,2)` forbidden-edge contribution now cancels exactly before
paying errors, rather than being charged twice as a full collision cost. -/
theorem forest_actual_local_shape_log_odds (H : Finset X) (G : SimpleGraph X)
    (t₁ t₂ : ForestShape) (D p q EH₁ EH₂ EC₁ EC₂ : ℝ)
    (hN : 0<(H.card:ℝ)) (hD : 0<D) (hp : p<1) (hq : 0<q)
    (hmass : t₂.mass=t₁.mass)
    (hL₁ : 0<((forestLabelings H G t₁ none).card:ℝ))
    (hL₂ : 0<((forestLabelings H G t₂ none).card:ℝ))
    (hHom₁ : |Real.log (((forestLabelings H G t₁ none).card:ℝ)/forestWholeScale (H.card:ℝ) D t₁)|≤EH₁)
    (hHom₂ : |Real.log (((forestLabelings H G t₂ none).card:ℝ)/forestWholeScale (H.card:ℝ) D t₂)|≤EH₂)
    (hEC₁ : EC₁≤1/2) (hEC₂ : EC₂≤1/2)
    (hChord₁ : |forestInducedCount H G t₁ none ∅/((forestLabelings H G t₁ none).card:ℝ)/
      (1-p)^(forestChordPairs t₁).card-1|≤EC₁)
    (hChord₂ : |forestInducedCount H G t₂ none ∅/((forestLabelings H G t₂ none).card:ℝ)/
      (1-p)^(forestChordPairs t₂).card-1|≤EC₂) :
    let i1 := forestInducedCount H G t₁ none ∅
    let i2 := forestInducedCount H G t₂ none ∅
    (0 < i1) ∧ (0 < i2) ∧
    |Real.log ((i2/q^t₂.edges)/(i1/q^t₁.edges))-
      ((t₂.edges:ℝ)-t₁.edges)*Real.log ((D/(H.card:ℝ))/(1-p)/q)|≤
      EH₁+EH₂+2*(EC₁+EC₂) := by
  have hSc (t : ForestShape) : 0<forestWholeScale (H.card:ℝ) D t := by
    unfold forestWholeScale
    exact mul_pos (pow_pos hN _) (pow_pos hD _)
  let w := fun t=>forestWholeScale (H.card:ℝ) D t*(1-p)^(forestChordPairs t).card
  let i1 := forestInducedCount H G t₁ none ∅
  let i2 := forestInducedCount H G t₂ none ∅
  let s₁ := i1/w t₁
  let s₂ := i2/w t₂
  obtain ⟨hi1,hs₁⟩ := forest_refined_induced_log i1 _ _ p _ EH₁ EC₁ hL₁ (hSc t₁) hp hEC₁ hHom₁ hChord₁
  obtain ⟨hi2,hs₂⟩ := forest_refined_induced_log i2 _ _ p _ EH₂ EC₂ hL₂ (hSc t₂) hp hEC₂ hHom₂ hChord₂
  have hw (t : ForestShape) : 0<w t := mul_pos (hSc t) (pow_pos (sub_pos.mpr hp) _)
  have hS₁ : 0<s₁ := div_pos hi1 (hw _)
  have hS₂ : 0<s₂ := div_pos hi2 (hw _)
  have hEdges (t : ForestShape) : t.edges≤t.mass := Nat.sub_le _ _ 
  have hChoose (t : ForestShape) : t.edges≤t.mass.choose 2 := by
    classical
    rw [←forest_shape_edge_card,←forest_position_card]
    exact (forestShapeGraph t).card_edgeFinset_le_card_choose_two
  refine ⟨hi1,hi2,?_⟩
  dsimp only
  change |Real.log ((i2/q^t₂.edges)/(i1/q^t₁.edges)) - _| ≤ _
  have hOdds := forest_common_nonedge_odds_ratio (H.card:ℝ) D q 1 p s₁ s₂ t₁.mass t₁.edges t₂.edges
    hN hD hq (by norm_num) hp hS₁ hS₂ (hEdges t₁) (hmass ▸ hEdges t₂)
    (hChoose _) (hmass ▸ hChoose t₂)
  dsimp only at hOdds
  have hei1 : i1=(H.card:ℝ)^(t₁.mass-t₁.edges)*D^t₁.edges*
      (1-p)^(t₁.mass.choose 2-t₁.edges)*s₁ := by
    rw [←forest_whole_scale_mass_edges,←forest_chord_pairs_card]
    change i1=w t₁*(i1/w t₁)
    field_simp [(hw t₁).ne']
  have hei2 : i2=(H.card:ℝ)^(t₁.mass-t₂.edges)*D^t₂.edges*
      (1-p)^(t₁.mass.choose 2-t₂.edges)*s₂ := by
    rw [←hmass,←forest_whole_scale_mass_edges,←forest_chord_pairs_card]
    change i2=w t₂*(i2/w t₂)
    field_simp [(hw t₂).ne']
  simp only [one_mul,←hei1,←hei2] at hOdds
  rw [hOdds,add_sub_cancel_left]
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact (add_le_add hs₂ hs₁).trans_eq (by ring))
end
end JSP960.CriticalQuery.FixedSample


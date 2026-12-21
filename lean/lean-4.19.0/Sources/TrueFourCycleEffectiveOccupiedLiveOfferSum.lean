module

public import TrueFourCycleEffectiveOccupiedCellMaskSum
public import TrueFourCycleEffectiveOccupiedOfferRoles
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1300000 in
/-- Chosen root orders form a subset of oriented live cells. -/
theorem effective_live_offers_occupied_reindex (g : Graph) (T : Finset Offer)
    (hT : ∀ t∈T,Eligible g t) (hs : ∀ e∈g.toFinset,e.1<e.2)
    (root : (t : ↥T)→Fin 3→{e // e∈faceEdges t.1})
    (hRoot : ∀ t,Function.Injective (root t)) :
    ∃ cell : (↥T)→EffectiveOccupiedLinkCells g,
      Function.Injective cell ∧
      (∀ t, ((cell t).2.1.1).1.1=(root t 0).1 ∧
        ((cell t).2.1.2).1.1=(root t 1).1 ∧
        edge (offEndpoint (cell t).1.1 ((cell t).2.1.1).1.1)
          (offEndpoint (cell t).1.1 ((cell t).2.1.2).1.1)=(root t 2).1) ∧
      ∀ h : ℝ, 0<h →
      ∀ f : ∀ u : GraphVertex g,Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ,
        (∑ t : ↥T,|f (cell t).1 (cell t).2.1.1 (cell t).2.1.2|) ≤
          ∑ u : GraphVertex g,effectiveOccupiedAbs (fun x y=>h*effectivePhysicalLink g u h x y) (f u) := by
  classical
  have hCodes (t : ↥T) := effective_oriented_offer_occupied_label g t.1 (hT _ t.2) (root t) (hRoot t)
  choose code hCode using hCodes
  let F := effectiveOccupiedLabelsToCell g hs ∘ code
  have hInj : Function.Injective F := (effectiveOccupiedLabelCellEquiv g hs).injective.comp
    (effective_occupied_anchor_decoder_injective code (fun t=>(hCode t).1))
  refine ⟨F,hInj,?_,?_⟩
  · intro t
    generalize hEq : code t = e
    rcases e with ⟨u,⟨x,y⟩,hc⟩
    have hFT : F t = effectiveOccupiedLabelsToCell g hs ⟨u,⟨(x,y),hc⟩⟩ :=
      congrArg (effectiveOccupiedLabelsToCell g hs) hEq
    have ht := hCode t
    rw [hEq] at ht
    have h1 : (F t).2.1.1.1.1=(root t 0).1 := by
      rw [hFT]
      exact ht.2.1.symm
    have h2 : (F t).2.1.2.1.1=(root t 1).1 := by
      rw [hFT]
      exact ht.2.2.1.symm
    refine ⟨h1,h2,?_⟩
    rcases ht with ⟨_,hR0,hR1,hR2⟩
    rw [hFT]
    dsimp only [effectiveOccupiedLabelsToCell]
    have hx : u.1≠x := by
      intro he
      have h' := hs _ hc.2.1
      rw [he,edge_of_le le_rfl] at h'
      exact (lt_irrefl _) h'
    have hy : u.1≠y := by
      intro he
      have h' := hs _ hc.2.2.1
      rw [he,edge_of_le le_rfl] at h'
      exact (lt_irrefl _) h'
    rw [effective_offEndpoint_of_canonical_leg _ _ hx,effective_offEndpoint_of_canonical_leg _ _ hy]
    exact hR2.symm
  · intro h hh f
    rw [←effective_occupied_cells_eq_mask_sum g hh f]
    exact effective_occupied_anchor_reindex_upper hs code (fun t=>(hCode t).1)
      (fun c=>|f c.1 c.2.1.1 c.2.1.2|) (fun _=>abs_nonneg _)

#print axioms effective_live_offers_occupied_reindex
end
end JSP960.TrueFourCycle


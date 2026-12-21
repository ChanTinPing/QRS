module

public import TrueFourCycleEffectiveOccupiedTriangleCells
public import TrueFourCycleEffectiveMixedGroupedActualABI
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Matrix JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

def effectiveOfferVertices (t : Offer) : Finset ℕ := {t.a,t.b,t.c}

theorem effective_offer_vertices_injective : Function.Injective effectiveOfferVertices := by
  intro t s he
  have hLow (t : Offer) (x : ℕ) (hx : x∈effectiveOfferVertices t) : t.a≤x := by
    simp only [effectiveOfferVertices,Finset.mem_insert,Finset.mem_singleton] at hx
    have h₁ := t.ab
    have h₂ := t.bc
    rcases hx with rfl|rfl|rfl <;> omega
  have hHigh (t : Offer) (x : ℕ) (hx : x∈effectiveOfferVertices t) : x≤t.c := by
    simp only [effectiveOfferVertices,Finset.mem_insert,Finset.mem_singleton] at hx
    have h₁ := t.ab
    have h₂ := t.bc
    rcases hx with rfl|rfl|rfl <;> omega
  have htA : t.a∈effectiveOfferVertices t := by simp [effectiveOfferVertices]
  have hsA : s.a∈effectiveOfferVertices s := by simp [effectiveOfferVertices]
  have htC : t.c∈effectiveOfferVertices t := by simp [effectiveOfferVertices]
  have hsC : s.c∈effectiveOfferVertices s := by simp [effectiveOfferVertices]
  have ha : t.a=s.a := le_antisymm (hLow t _ (he.symm ▸ hsA)) (hLow s _ (he ▸ htA))
  have hc : t.c=s.c := le_antisymm (hHigh s _ (he ▸ htC)) (hHigh t _ (he.symm ▸ hsC))
  have hb : t.b=s.b := by
    have htB : t.b∈effectiveOfferVertices s := he ▸ (by simp [effectiveOfferVertices])
    simp only [effectiveOfferVertices,Finset.mem_insert,Finset.mem_singleton] at htB
    have ht₁ := t.ab
    have ht₂ := t.bc
    rcases htB with h|h|h
    · omega
    · exact h
    · omega
  cases t
  cases s
  simp_all

theorem effective_occupied_anchor_decoder_injective {g : Graph} {E : Finset Offer}
    (code : (↥E)→EffectiveOccupiedTriangleLabels g)
    (hCode : ∀ t, effectiveOfferVertices t.1 = {(code t).1.1,(code t).2.1.1,(code t).2.1.2}) :
    Function.Injective code := by
  intro t s h
  have h' : effectiveOfferVertices t.1=effectiveOfferVertices s.1 := by
    rw [hCode t,hCode s,h]
  exact Subtype.ext (effective_offer_vertices_injective h')

theorem effective_occupied_anchor_reindex_upper {g : Graph} {E : Finset Offer}
    (hs : ∀ e∈g.toFinset,e.1<e.2)
    (code : (↥E)→EffectiveOccupiedTriangleLabels g)
    (hCode : ∀ t, effectiveOfferVertices t.1 = {(code t).1.1,(code t).2.1.1,(code t).2.1.2})
    (w : EffectiveOccupiedLinkCells g→ℝ) (hw : ∀ x,0≤w x) :
    (∑ t : (↥E),w (effectiveOccupiedLabelsToCell g hs (code t)))≤∑ x,w x := by
  let F : (↥E) ↪ EffectiveOccupiedLinkCells g :=
    ⟨fun t=>effectiveOccupiedLabelsToCell g hs (code t),
      (effectiveOccupiedLabelCellEquiv g hs).injective.comp
        (effective_occupied_anchor_decoder_injective code hCode)⟩
  change (∑ t : (↥E),w (F t))≤_
  rw [←Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>hw x)

#print axioms effective_occupied_anchor_reindex_upper
end
end JSP960.TrueFourCycle


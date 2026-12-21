module

public import TrueFourCycleLongInjectivePhysicalRowSharp
public import BookPrivateCavitySameMStaticTrueDegreeGateHostCompletion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveTrunkOffers (T : Finset Offer) (e : Edge)
    (p : Option Offer) (Old : Finset ℕ) : Finset Offer :=
  (degreeGateFirstOffers T e p).filter (fun t=>degreeGateThird e t∉Old)

theorem longInjective_trunk_offer_card (T : Finset Offer) (e : Edge)
    (p : Option Offer) (Old : Finset ℕ) :
    (longInjectiveTrunkOffers T e p Old).card≤(edgeHitChoices T e).card ∧
    (edgeHitChoices T e).card≤(longInjectiveTrunkOffers T e p Old).card+Old.card+1 := by
  let M := edgeHitChoices T e
  let Good := longInjectiveTrunkOffers T e p Old
  let B := M.filter (fun t=>degreeGateThird e t∈Old)
  have hBad : B.card≤Old.card := by
    have hImage : B.image (degreeGateThird e)⊆Old := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp ht).2
    have H : (B.image (degreeGateThird e)).card=B.card := by
      apply card_image_of_injOn
      intro t ht s hs hEq
      exact degree_gate_offer_third_injective e t s
        (mem_filter.mp (mem_filter.mp ht).1).2
        (mem_filter.mp (mem_filter.mp hs).1).2 hEq
    rw [←H]
    exact card_le_card hImage
  let Parent : Finset Offer := match p with | none=>∅ | some t=>{t}
  have hParent : Parent.card≤1 := by cases p <;> simp [Parent]
  have hS : Good⊆M := by
    intro t ht
    obtain ⟨hT,_⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp hT).1,(mem_filter.mp hT).2.2⟩
  have hCover : M⊆Good∪B∪Parent := by
    intro t ht
    by_cases hV : degreeGateThird e t∈Old
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,hV⟩))
    · by_cases hp : some t=p
      · exact mem_union_right _ (by simp [Parent,←hp])
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨(mem_filter.mp ht).1,hp,(mem_filter.mp ht).2⟩,hV⟩))
  have hC := (card_le_card hCover).trans (card_union_le _ _)
  have hB := card_union_le Good B
  exact ⟨card_le_card hS,by change M.card ≤ Good.card + Old.card + 1; omega⟩

theorem longInjective_two_actual_children (e : Edge) (t : Offer)
    (hS : e.1<e.2) (he : e∈t.edges) :
    (degreeGateFirstChildren e t).card=2 := by
  have H := degree_gate_third_desc e t he
  let z := degreeGateThird e t
  have hNe : edge e.1 z≠edge e.2 z := by
    intro h
    rcases edge_eq_iff.mp h with h|h
    · exact hS.ne h.1
    · exact H.1 h.1.symm
  unfold degreeGateFirstChildren
  rw [H.2.2]
  simp [z,show canonicalEdge e.1 (degreeGateThird e t)≠
      canonicalEdge e.2 (degreeGateThird e t) from hNe]

/-- Actual row counts give the two-sided one-step trunk law. The old
pool includes the full accumulated label set, and a literal parent
is excluded independently (it can already be old). -/
theorem longInjective_trunk_accepted_row
    (N : ℕ) (hN : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hz : physicalCompleteStateOK N z) (hStripe : longInjectiveStripe N z)
    (e : Edge) (he : e∈z.graph) (p : Option Offer) (Old : Finset ℕ) :
    let h := sharedBFLD N z.index
    let δ := longInjectiveDelta N z.index
    let T := liveProposals (physicalCompleteOffers N) z.graph
    let C := (longInjectiveTrunkOffers T e p Old).card
    h*(1-δ)-Old.card-1≤(C:ℝ) ∧ (C:ℝ)≤h*(1+δ) := by
  intro h δ T C
  have H := (longInjective_actual_live_row hN z hi hz hStripe).2.2.2.2 e he
  rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at H
  have hX := longInjective_trunk_offer_card T e p Old
  have hU : (C:ℝ)≤(edgeHitChoices T e).card := by exact_mod_cast hX.1
  have hL : ((edgeHitChoices T e).card:ℝ)≤(C:ℝ)+Old.card+1 := by exact_mod_cast hX.2
  obtain ⟨h1,h2⟩ := abs_le.mp H
  exact ⟨by nlinarith only [h1,hL],by nlinarith only [h2,hU]⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

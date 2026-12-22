module

public import BookPrivateCavitySameMStaticTrueDegreeGateReducedWords
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_allowed_reduced_iff (T U : Finset Offer) (hUT : U⊆T)
    (e : Edge) (p : Option Offer) (w : DegreeGateWord) :
    degreeGateAllowedWord U e p w ↔ degreeGateAllowedWord T e p w ∧ degreeGateWordUses U w := by
  constructor
  · intro hw
    have hU := degree_gate_allowed_uses U w e p hw
    exact ⟨degree_gate_allowed_restrict U T w e p hw (fun t ht => hUT (hU t ht)), hU⟩
  · exact fun h => degree_gate_allowed_restrict T U w e p h.1 h.2

theorem degree_gate_reduced_word_image (u v : ℕ) (s0 : Offer) (T U : Finset Offer)
    (hUT : U⊆T) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    let b := degreeGateLayers U (degreeGateCoverStart u v s0) d
    let hb := degree_gate_tree_layers U _ (degree_gate_tree_start u v s0) d
    (degreeGateResidents c hc U).image (degreeGateResourceCode c hc) =
      b.graph.toFinset.image (degreeGateResourceCode b hb) := by
  intro c hc b hb
  ext w
  have hRes := degree_gate_resident_word_image_iff u v s0 T U d w
  dsimp only at hRes
  rw [hRes]
  have hBall : w∈b.graph.toFinset.image (degreeGateResourceCode b hb) ↔
      degreeGateAllowedWord U (canonicalEdge u v) none w ∧ w.length≤d := by
    have hEx := degree_gate_physical_ball_words u v s0 U d w
    dsimp only at hEx
    rw [←hEx]
    constructor
    · intro H
      obtain ⟨e,he,h⟩ := mem_image.mp H
      have he' : e∈b.graph := List.mem_toFinset.mp he
      exact ⟨e,he',by simpa only [degreeGateResourceCode,dite_eq_left he'] using h⟩
    · rintro ⟨e,he,h⟩
      have he' : e∈b.graph := he
      exact mem_image.mpr ⟨e,List.mem_toFinset.mpr he',by rwa [degreeGateResourceCode,dite_eq_left he']⟩
  rw [hBall,degree_gate_allowed_reduced_iff T U hUT]
  tauto

theorem degree_gate_reduced_offer_image (u v : ℕ) (s0 : Offer) (T U : Finset Offer)
    (hUT : U⊆T) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    let b := degreeGateLayers U (degreeGateCoverStart u v s0) d
    let hb := degree_gate_tree_layers U _ (degree_gate_tree_start u v s0) d
    (degreeGateResidentOffers c hc U).image (degreeGateCandidateCode c hc) =
      b.roster.image (degreeGateCandidateCode b hb) := by
  intro c hc b hb
  ext z
  have hRes := degree_gate_resident_offer_image_iff u v s0 T U d z
  dsimp only at hRes
  rw [hRes]
  have hBall : z∈b.roster.image (degreeGateCandidateCode b hb) ↔
      DegreeGateWordOfferOK U (canonicalEdge u v) d z.1 z.2 := by
    have hEx := degree_gate_physical_ball_offers u v s0 U d z.1 z.2
    dsimp only at hEx
    rw [←hEx]
    have hz : (z.1,z.2)=z := rfl
    simp only [hz]
    constructor
    · intro H
      obtain ⟨t,ht,h⟩ := mem_image.mp H
      exact ⟨t,ht,by simpa only [degreeGateCandidateCode,dite_eq_left ht] using h⟩
    · rintro ⟨t,ht,h⟩
      have ht' : t∈b.roster := ht
      exact mem_image.mpr ⟨t,ht',by rwa [degreeGateCandidateCode,dite_eq_left ht']⟩
  rw [hBall]
  simp only [DegreeGateWordOfferOK,degree_gate_allowed_reduced_iff T U hUT]
  constructor
  · rintro ⟨⟨hw,hd,_,hBack,hInc⟩,ht,hUse⟩
    exact ⟨⟨hw,hUse⟩,hd,ht,hBack,hInc⟩
  · rintro ⟨⟨hw,hUse⟩,hd,ht,hBack,hInc⟩
    exact ⟨⟨hw,hd,hUT ht,hBack,hInc⟩,ht,hUse⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

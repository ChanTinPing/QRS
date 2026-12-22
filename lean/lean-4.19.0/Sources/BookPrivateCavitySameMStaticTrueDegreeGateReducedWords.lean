module

public import BookPrivateCavitySameMStaticTrueDegreeGateReducedComponent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_resident_word_image_iff (u v : ℕ) (s0 : Offer) (T U : Finset Offer)
    (d : ℕ) (w : DegreeGateWord) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    w∈(degreeGateResidents c hc U).image (degreeGateResourceCode c hc) ↔
      (degreeGateAllowedWord T (canonicalEdge u v) none w ∧ w.length≤d) ∧ degreeGateWordUses U w := by
  intro c hc
  constructor
  · intro h
    obtain ⟨e,he,hCode⟩ := mem_image.mp h
    obtain ⟨hG,hU⟩ := mem_filter.mp he
    have hG' := List.mem_toFinset.mp hG
    have hAddr : degreeGateResourceAddress c hc e hG'=w := by
      simpa only [degreeGateResourceCode,dite_eq_left hG'] using hCode
    exact ⟨(degree_gate_physical_ball_words u v s0 T d w).mp ⟨e,hG',hAddr⟩, hCode ▸ hU⟩
  · rintro ⟨hWord,hUse⟩
    obtain ⟨e,he,hAddr⟩ := (degree_gate_physical_ball_words u v s0 T d w).mpr hWord
    have he' : e∈c.graph := he
    have hCode : degreeGateResourceCode c hc e=w := by
      rw [degreeGateResourceCode,dite_eq_left he']
      exact hAddr
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr he,hCode.symm ▸ hUse⟩,hCode⟩

theorem degree_gate_resident_offer_image_iff (u v : ℕ) (s0 : Offer) (T U : Finset Offer)
    (d : ℕ) (z : DegreeGateWord×Offer) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    z∈(degreeGateResidentOffers c hc U).image (degreeGateCandidateCode c hc) ↔
      DegreeGateWordOfferOK T (canonicalEdge u v) d z.1 z.2 ∧ z.2∈U ∧ degreeGateWordUses U z.1 := by
  intro c hc
  constructor
  · intro h
    obtain ⟨t,ht,hCode⟩ := mem_image.mp h
    obtain ⟨ht',hτ,hPar⟩ := mem_filter.mp ht
    have hAddr : degreeGateOfferAddress c hc t ht'=z := by
      simpa only [degreeGateCandidateCode,dite_eq_left ht'] using hCode
    have he : degreeGateBirthParent t∈c.graph := (c.live t ht').1
    have hWord : degreeGateResourceCode c hc (degreeGateBirthParent t)=z.1 := by
      rw [degreeGateResourceCode,dite_eq_left he]
      exact congrArg Prod.fst hAddr
    exact ⟨(degree_gate_physical_ball_offers u v s0 T d z.1 z.2).mp ⟨t,ht',hAddr⟩,
      (congrArg Prod.snd hAddr) ▸ hτ,hWord ▸ (mem_filter.mp hPar).2⟩
  · rintro ⟨hWord,hτ,hUse⟩
    obtain ⟨t,ht,hAddr⟩ := (degree_gate_physical_ball_offers u v s0 T d z.1 z.2).mpr hWord
    have ht' : t∈c.roster := ht
    have he : degreeGateBirthParent t∈c.graph := (c.live t ht').1
    have hPar : degreeGateResourceCode c hc (degreeGateBirthParent t)=z.1 := by
      rw [degreeGateResourceCode,dite_eq_left he]
      exact congrArg Prod.fst hAddr
    have hType : c.physical t=z.2 := congrArg Prod.snd hAddr
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨ht',hType.symm ▸ hτ,mem_filter.mpr
      ⟨List.mem_toFinset.mpr he,hPar.symm ▸ hUse⟩⟩,?_⟩
    simpa only [degreeGateCandidateCode,dite_eq_left ht'] using hAddr
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

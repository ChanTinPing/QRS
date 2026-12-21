module

public import TrueFourCycleIndependentOffFreshAncestorVerticesTops
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem off_fresh_offer_edge_sorted (t : Offer) (e : Edge)
    (he : e∈t.edges) : e.1<e.2 := by
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact t.ab
  · exact t.bc
  · exact t.ab.trans t.bc

private theorem off_fresh_offer_contains_endpoint (t : Offer) (x y : ℕ)
    (he : canonicalEdge x y∈t.edges) :
    x=t.a ∨ x=t.b ∨ x=t.c := by
  unfold canonicalEdge at he
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
  by_cases h : x≤y
  · rw [min_eq_left h,max_eq_right h] at he
    rcases he with he|he|he
    · exact Or.inl (congrArg Prod.fst he)
    · exact Or.inr (Or.inl (congrArg Prod.fst he))
    · exact Or.inl (congrArg Prod.fst he)
  · have h' : y≤x := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [min_eq_right h',max_eq_left h'] at he
    rcases he with he|he|he
    · exact Or.inr (Or.inl (congrArg Prod.snd he))
    · exact Or.inr (Or.inr (congrArg Prod.snd he))
    · exact Or.inr (Or.inr (congrArg Prod.snd he))

private theorem off_fresh_offer_third_of_known_vertex (t : Offer) (e : Edge) (z : ℕ)
    (he : e∈t.edges) (hz : z=t.a ∨ z=t.b ∨ z=t.c)
    (h₁ : z≠e.1) (h₂ : z≠e.2) : degreeGateThird e t=z := by
  rcases hz with rfl|rfl|rfl
  all_goals
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    all_goals first | exact (h₁ rfl).elim | exact (h₂ rfl).elim |
      simp [degreeGateThird,ne_of_lt t.ab,ne_of_lt t.bc,ne_of_lt (t.ab.trans t.bc),
        ne_of_gt t.ab,ne_of_gt t.bc,ne_of_gt (t.ab.trans t.bc)]

/-- The formal new top paints to the literal third label of the
physical face at its actual parent; no atlas-wide injectivity used. -/
theorem off_fresh_atlas_birth_top_readout
    (S : DegreeGateCoverChart) (t : Offer) (ht : t∈S.roster) :
    degreeGateThird (degreeGatePaintEdge S.φ (degreeGateBirthParent t)) (S.physical t) =
      S.φ t.c := by
  have hm (e : Edge) (he : e∈t.edges) :
      degreeGatePaintEdge S.φ e∈(S.physical t).edges := by
    apply List.mem_toFinset.mp
    rw [←S.label t ht]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)
  have hp := hm (degreeGateBirthParent t) (by simp [degreeGateBirthParent,Offer.edges])
  have ha := hm (t.a,t.c) (by simp [Offer.edges])
  have hb := hm (t.b,t.c) (by simp [Offer.edges])
  have ha' : S.φ t.c≠S.φ t.a := by
    intro h
    have hs := off_fresh_offer_edge_sorted _ _ ha
    change min (S.φ t.a) (S.φ t.c)<max (S.φ t.a) (S.φ t.c) at hs
    simp [h] at hs
  have hb' : S.φ t.c≠S.φ t.b := by
    intro h
    have hs := off_fresh_offer_edge_sorted _ _ hb
    change min (S.φ t.b) (S.φ t.c)<max (S.φ t.b) (S.φ t.c) at hs
    simp [h] at hs
  have hza : canonicalEdge (S.φ t.c) (S.φ t.a)∈(S.physical t).edges := by
    simpa [degreeGatePaintEdge,canonicalEdge,min_comm,max_comm] using ha
  apply off_fresh_offer_third_of_known_vertex _ _ _ hp
    (off_fresh_offer_contains_endpoint _ _ _ hza)
  · change S.φ t.c≠min (S.φ t.a) (S.φ t.b)
    by_cases h : S.φ t.a≤S.φ t.b
    · simpa only [min_eq_left h] using ha'
    · simpa only [min_eq_right (le_of_lt (lt_of_not_ge h))] using hb'
  · change S.φ t.c≠max (S.φ t.a) (S.φ t.b)
    by_cases h : S.φ t.a≤S.φ t.b
    · simpa only [max_eq_right h] using hb'
    · simpa only [max_eq_left (le_of_lt (lt_of_not_ge h))] using ha'

#print axioms off_fresh_atlas_birth_top_readout
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

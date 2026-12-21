module

public import BookPrivateCavitySameMStaticTrueDegreeGateWordSound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

abbrev DegreeGateWord := List (Offer×Edge)

def degreeGateOfferAddress (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (t : Offer) (ht : t∈s.roster) : DegreeGateWord×Offer :=
  (degreeGateResourceAddress s hs (degreeGateBirthParent t) (s.live t ht).1,s.physical t)

theorem degree_gate_offer_address_injective
    (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (t u : Offer) (ht : t∈s.roster) (hu : u∈s.roster)
    (h : degreeGateOfferAddress s hs t ht=degreeGateOfferAddress s hs u hu) : t=u := by
  have hp := degree_gate_resource_address_injective s hs (degreeGateBirthParent t)
    (degreeGateBirthParent u) (s.live t ht).1 (s.live u hu).1 (congrArg Prod.fst h)
  apply s.localUnique t ht u hu (congrArg Prod.snd h)
  refine ⟨degreeGateBirthParent t,by simp [degreeGateBirthParent,Offer.edges],?_⟩
  rw [hp]
  simp [degreeGateBirthParent,Offer.edges]

def degreeGateOfferWordProfile (root : Edge) (w : DegreeGateWord) (t : Offer) : Finset DegreeGateWord :=
  insert w ((t.edges.toFinset.erase (degreeGateWordEnd root w)).image fun e=>w++[(t,e)])

def degreeGateSyntheticOfferWordProfile (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (t : Offer) (ht : t∈s.roster) : Finset DegreeGateWord :=
  (t.edges.toFinset.attach).image fun e=>
    degreeGateResourceAddress s hs e.1 (eligible_iff_edges.mp (s.live t ht) e.1 (List.mem_toFinset.mp e.2))

/-- The three resource addresses of a candidate depend only on the
physical parent address and physical triangle type. This gives exact
incidence preservation when comparing separately built covers. -/
theorem degree_gate_offer_word_profile (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (t : Offer) (ht : t∈s.roster) :
    degreeGateSyntheticOfferWordProfile s hs t ht =
      degreeGateOfferWordProfile (degreeGatePaintEdge s.φ (0,1))
        (degreeGateOfferAddress s hs t ht).1 (degreeGateOfferAddress s hs t ht).2 := by
  classical
  let p := degreeGateBirthParent t
  let hp : p∈s.graph := (s.live t ht).1
  let W := degreeGateResourceAddress s hs p hp
  let τ := s.physical t
  have hW : degreeGateWordEnd (degreeGatePaintEdge s.φ (0,1)) W=degreeGatePaintEdge s.φ p :=
    degree_gate_address_current s hs p hp
  have hPE : p∈t.edges := by simp [p,degreeGateBirthParent,Offer.edges]
  change _ = degreeGateOfferWordProfile _ W τ
  unfold degreeGateOfferWordProfile
  rw [hW]
  ext q
  constructor
  · intro hq
    obtain ⟨⟨e,he⟩,_,rfl⟩ := mem_image.mp hq
    have hEG := eligible_iff_edges.mp (s.live t ht) e (List.mem_toFinset.mp he)
    have hCases : e=p ∨ degreeGateBirthChild t e := by
      simpa [p,degreeGateBirthParent,degreeGateBirthChild,Offer.edges,or_comm,or_left_comm,or_assoc] using he
    rcases hCases with hh|hc
    · subst e
      exact mem_insert_self _ _
    · apply mem_insert_of_mem
      have hφ : degreeGatePaintEdge s.φ e∈τ.edges.toFinset := by
        rw [←s.label t ht]
        exact mem_image_of_mem _ he
      have hNe : degreeGatePaintEdge s.φ e≠degreeGatePaintEdge s.φ p := by
        intro hEq
        have h := (degree_gate_local_edge_bijective s t ht).2.1 he (List.mem_toFinset.mpr hPE) hEq
        have hh := (degree_gate_tree_parent_decreases s e t ht hc).2
        exact hh.ne (congrArg Prod.snd h.symm)
      exact mem_image.mpr ⟨degreeGatePaintEdge s.φ e,mem_erase.mpr ⟨hNe,hφ⟩,
        (degree_gate_birth_address_of_known s hs t ht e hEG hc).symm⟩
  · intro hq
    rcases mem_insert.mp hq with hq|hq
    · subst q
      exact mem_image.mpr ⟨⟨p,List.mem_toFinset.mpr hPE⟩,mem_attach _ _,rfl⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hq
      obtain ⟨hNE,hE⟩ := mem_erase.mp he
      obtain ⟨r,⟨hr,hPaint⟩,_⟩ := degree_gate_local_edge_unique s t ht e (List.mem_toFinset.mp hE)
      have hOther : r≠p := by
        intro hR
        exact hNE (hPaint.symm.trans (congrArg (degreeGatePaintEdge s.φ) hR))
      have hChild : degreeGateBirthChild t r := by
        have hCases : r=p ∨ degreeGateBirthChild t r := by
          simpa [p,degreeGateBirthParent,degreeGateBirthChild,Offer.edges,or_comm,or_left_comm,or_assoc] using hr
        exact hCases.resolve_left hOther
      refine mem_image.mpr ⟨⟨r,List.mem_toFinset.mpr hr⟩,mem_attach _ _,?_⟩
      rw [degree_gate_birth_address_of_known s hs t ht r (eligible_iff_edges.mp (s.live t ht) r hr) hChild,hPaint]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

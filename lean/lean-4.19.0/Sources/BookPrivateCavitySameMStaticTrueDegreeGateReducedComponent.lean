module

public import BookPrivateCavitySameMStaticTrueDegreeGateComponent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateReducedTypes (T : Finset Offer) (τ : Offer) : Finset Offer :=
  T.filter fun t=>Disjoint t.edges.toFinset τ.edges.toFinset

def degreeGateWordUses (T : Finset Offer) (W : DegreeGateWord) : Prop :=
  ∀ t∈W,t.1∈T

def degreeGateResidents (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) (T : Finset Offer) :
    Finset Edge := s.graph.toFinset.filter fun e=>degreeGateWordUses T (degreeGateResourceCode s hs e)

def degreeGateResidentOffers (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) (T : Finset Offer) :
    Finset Offer := s.roster.filter fun t=>s.physical t∈T ∧ degreeGateBirthParent t∈degreeGateResidents s hs T

theorem degree_gate_allowed_uses (T : Finset Offer) (W : DegreeGateWord) (e : Edge) (p : Option Offer)
    (h : degreeGateAllowedWord T e p W) : degreeGateWordUses T W := by
  induction W generalizing e p with
  | nil => simp [degreeGateWordUses]
  | cons z A ih =>
    obtain ⟨t,r⟩ := z
    obtain ⟨ht,_,_,_,_,hA⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · simpa only [h] using ht
    · exact ih r (some t) hA v h

theorem degree_gate_allowed_restrict (T U : Finset Offer) (W : DegreeGateWord) (e : Edge) (p : Option Offer)
    (h : degreeGateAllowedWord T e p W) (hU : degreeGateWordUses U W) :
    degreeGateAllowedWord U e p W := by
  induction W generalizing e p with
  | nil => trivial
  | cons z A ih =>
    obtain ⟨t,r⟩ := z
    obtain ⟨_,hPrev,hInc,hr,hr0,hA⟩ := h
    exact ⟨hU (t,r) (by simp),hPrev,hInc,hr,hr0,ih r (some t) hA (fun v hv=>hU v (by simp [hv]))⟩

theorem degree_gate_resident_root (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) (T : Finset Offer) :
    (0,1)∈degreeGateResidents s hs T := by
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr hs.root_mem,?_⟩
  simp [degreeGateResourceCode,hs.root_mem,degree_gate_resource_address_root,degreeGateWordUses]

theorem degree_gate_resident_incidence (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) (T : Finset Offer)
    (t : Offer) (ht : t∈s.roster) (hType : s.physical t∈T) (e : Edge) (he : e∈t.edges) :
    e∈degreeGateResidents s hs T ↔ degreeGateBirthParent t∈degreeGateResidents s hs T := by
  let p := degreeGateBirthParent t
  have hp : p∈s.graph := (s.live t ht).1
  have he' := eligible_iff_edges.mp (s.live t ht) e he
  have heC : e=p ∨ degreeGateBirthChild t e := by
    simpa [p,degreeGateBirthParent,degreeGateBirthChild,Offer.edges,or_comm,or_left_comm,or_assoc] using he
  rcases heC with h|h
  · rw [h]
  · have hp' : degreeGateBirthParent t∈s.graph := hp
    simp only [degreeGateResidents,mem_filter,List.mem_toFinset,he',hp',true_and]
    simp only [degreeGateResourceCode,dite_eq_left he',dite_eq_left hp']
    rw [degree_gate_birth_address_of_known s hs t ht e he' h]
    simp only [degreeGateWordUses,List.mem_append,List.mem_singleton]
    constructor
    · intro H q hq
      exact H q (Or.inl hq)
    · intro H q hq
      rcases hq with hq|rfl
      · exact H q hq
      · exact hType

theorem degree_gate_residents_prune_survive (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (T : Finset Offer) (τ : Offer) (hRoot : degreeGatePaintEdge s.φ (0,1)∉τ.edges) :
    degreeGateResidents s hs (degreeGateReducedTypes T τ) ⊆
      (degreeGateFiltered s.graph (degreeGateSameType s τ)).toFinset := by
  intro e he
  obtain ⟨hG,hW⟩ := mem_filter.mp he
  have hG' := List.mem_toFinset.mp hG
  apply List.mem_toFinset.mpr
  apply degree_gate_pruned_edge_forward s τ e hG'
  by_cases hR : e=(0,1)
  · exact hR.symm ▸ hRoot
  · let t := degreeGateBirthOf hs e hG' hR
    obtain ⟨ht,hC⟩ := degree_gate_birth_of_spec hs e hG' hR
    have hMail : (s.physical t,degreeGatePaintEdge s.φ e)∈degreeGateResourceCode s hs e := by
      rw [degreeGateResourceCode,dite_eq_left hG',degree_gate_birth_address_of_known s hs t ht e hG' hC]
      simp
    have hType : s.physical t∈degreeGateReducedTypes T τ := hW _ hMail
    have heT : e∈t.edges := by
      change degreeGateBirthChild t e at hC
      rcases hC with h|h
      · exact (congrArg (fun z=>z∈t.edges) h).mpr (by simp [Offer.edges])
      · exact (congrArg (fun z=>z∈t.edges) h).mpr (by simp [Offer.edges])
    have heProj := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr heT)
    rw [s.label t ht] at heProj
    intro hKill
    exact disjoint_left.mp (mem_filter.mp hType).2 heProj (List.mem_toFinset.mpr hKill)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

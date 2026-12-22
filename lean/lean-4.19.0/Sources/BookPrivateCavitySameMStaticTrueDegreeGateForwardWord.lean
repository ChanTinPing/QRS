module

public import BookPrivateCavitySameMStaticTrueDegreeGateAddress
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_child_ne_root (t : Offer) (e : Edge) (he : degreeGateBirthChild t e) : e≠(0,1) := by
  have h := degree_gate_child_top t e he
  have ha := t.ab
  have hb := t.bc
  intro heq
  rw [heq] at h
  omega

theorem degree_gate_birth_address_of_known (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (u : Offer) (hu : u∈s.roster) (r : Edge) (hr : r∈s.graph) (hChild : degreeGateBirthChild u r) :
    degreeGateResourceAddress s hs r hr =
      degreeGateResourceAddress s hs (degreeGateBirthParent u)
        (degree_gate_tree_parent_decreases s r u hu hChild).1 ++
      [(s.physical u,degreeGatePaintEdge s.φ r)] := by
  have hne := degree_gate_child_ne_root u r hChild
  have hEq := (Classical.choose_spec (hs.unique_birth r hr hne)).2 u ⟨hu,hChild⟩
  have h := degree_gate_resource_address_step s hs r hr hne
  dsimp only at h
  change u=degreeGateBirthOf hs r hr hne at hEq
  subst u
  exact h

theorem degree_gate_birth_last_address (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (u : Offer) (hu : u∈s.roster) (r : Edge) (hr : r∈s.graph) (hChild : degreeGateBirthChild u r) :
    (degreeGateResourceAddress s hs r hr).getLast?=some (s.physical u,degreeGatePaintEdge s.φ r) := by
  rw [degree_gate_birth_address_of_known s hs u hu r hr hChild]
  simp

/-- At a synthetic resource, a real type other than the preceding
type must lift as a forward child, and each real outgoing edge
extends the canonical rooted address by exactly the specified letter. -/
theorem degree_gate_forward_word (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (t : Offer) (hFull : degreeGateFullAt s t e)
    (hInc : degreeGatePaintEdge s.φ e∈t.edges)
    (hBack : (degreeGateResourceAddress s hs e he).getLast?.map Prod.fst≠some t)
    (r : Edge) (hr : r∈t.edges) (hne : r≠degreeGatePaintEdge s.φ e) :
    ∃ u∈s.roster,∃ q,∃ hq : q∈s.graph,
      s.physical u=t ∧ degreeGateBirthParent u=e ∧ degreeGateBirthChild u q ∧
      degreeGatePaintEdge s.φ q=r ∧
      degreeGateResourceAddress s hs q hq = degreeGateResourceAddress s hs e he ++ [(t,r)] := by
  obtain ⟨u,hu,ht,hE⟩ := hFull hInc
  have hParent : degreeGateBirthParent u=e := by
    have hE' : e=degreeGateBirthParent u ∨ degreeGateBirthChild u e := by
      simpa [degreeGateBirthParent,degreeGateBirthChild,Offer.edges,or_comm,or_left_comm,or_assoc] using hE
    rcases hE' with h|h
    · exact h.symm
    · have hh := degree_gate_birth_last_address s hs u hu e he h
      apply False.elim
      apply hBack
      rw [hh]
      change some (s.physical u)=some t
      rw [ht]
  obtain ⟨q,⟨hQu,hQR⟩,_⟩ := degree_gate_local_edge_unique s u hu r (ht.symm ▸ hr)
  have hQ := eligible_iff_edges.mp (s.live u hu) q hQu
  have hChild : degreeGateBirthChild u q := by
    have hQ' : q=degreeGateBirthParent u ∨ degreeGateBirthChild u q := by
      simpa [degreeGateBirthParent,degreeGateBirthChild,Offer.edges,or_comm,or_left_comm,or_assoc] using hQu
    rcases hQ' with h|h
    · exact False.elim (hne (hQR.symm.trans (congrArg (degreeGatePaintEdge s.φ) (h.trans hParent))))
    · exact h
  refine ⟨u,hu,q,hQ,ht,hParent,hChild,hQR,?_⟩
  rw [degree_gate_birth_address_of_known s hs u hu q hQ hChild,ht,hQR]
  congr 1
  have hEq := congrArg (fun z=>if hz : z∈s.graph then degreeGateResourceAddress s hs z hz else []) hParent
  have hParMem := (degree_gate_tree_parent_decreases s q u hu hChild).1
  simpa only [dite_eq_left hParMem,dite_eq_left he] using hEq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

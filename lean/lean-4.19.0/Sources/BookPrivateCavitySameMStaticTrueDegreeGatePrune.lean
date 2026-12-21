module

public import BookPrivateCavitySameMStaticTrueDegreeGateBirth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateSameType (s : DegreeGateCoverChart) (T : Offer) : Finset Offer :=
  s.roster.filter fun u=>s.physical u=T

theorem degree_gate_pruned_edge_forward (s : DegreeGateCoverChart) (T : Offer)
    (e : Edge) (he : e∈s.graph)
    (hPhysical : degreeGatePaintEdge s.φ e∉T.edges) :
    e∈degreeGateFiltered s.graph (degreeGateSameType s T) := by
  simp only [degreeGateFiltered,List.mem_filter,decide_eq_true_eq]
  refine ⟨he,?_⟩
  intro z hz hez
  obtain ⟨hzL,hType⟩ := mem_filter.mp hz
  have hProj := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr hez)
  rw [s.label z hzL,hType] at hProj
  exact hPhysical (List.mem_toFinset.mp hProj)

def degreeGateFullAt (s : DegreeGateCoverChart) (T : Offer) (e : Edge) : Prop :=
  degreeGatePaintEdge s.φ e∈T.edges→∃ u∈s.roster,s.physical u=T ∧ e∈u.edges

/-- At every resource with a locally complete roster the prune exactly
deletes the preimage of the three physical resources. At a finite
truncation boundary only the forward survival implication is asserted. -/
theorem degree_gate_pruned_edge_iff (s : DegreeGateCoverChart) (T : Offer)
    (e : Edge) (he : e∈s.graph) (hFull : degreeGateFullAt s T e) :
    e∈degreeGateFiltered s.graph (degreeGateSameType s T) ↔
      degreeGatePaintEdge s.φ e∉T.edges := by
  refine ⟨?_,degree_gate_pruned_edge_forward s T e he⟩
  intro h hPhys
  obtain ⟨u,hu,hType,hInc⟩ := hFull hPhys
  simp only [degreeGateFiltered,List.mem_filter,decide_eq_true_eq] at h
  exact h.2 u (mem_filter.mpr ⟨hu,hType⟩) hInc

theorem degree_gate_pruned_offer_iff (s : DegreeGateCoverChart) (T u : Offer) (hu : u∈s.roster)
    (hFull : ∀ e∈u.edges,degreeGateFullAt s T e) :
    Eligible (degreeGateFiltered s.graph (degreeGateSameType s T)) u ↔
      Disjoint (s.physical u).edges.toFinset T.edges.toFinset := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro z hz ht
    rw [←s.label u hu] at hz
    obtain ⟨e,he,heq⟩ := mem_image.mp hz
    have hf := eligible_iff_edges.mp (s.live u hu) e (List.mem_toFinset.mp he)
    have hp := eligible_iff_edges.mp h e (List.mem_toFinset.mp he)
    exact ((degree_gate_pruned_edge_iff s T e hf (hFull e (List.mem_toFinset.mp he))).mp hp)
      (heq.symm ▸ List.mem_toFinset.mp ht)
  · intro h
    apply eligible_iff_edges.mpr
    intro e he
    apply degree_gate_pruned_edge_forward s T e (eligible_iff_edges.mp (s.live u hu) e he)
    intro ht
    have hz := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr he)
    rw [s.label u hu] at hz
    exact disjoint_left.mp h hz (List.mem_toFinset.mpr ht)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

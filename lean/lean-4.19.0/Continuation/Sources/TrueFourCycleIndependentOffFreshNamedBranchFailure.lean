module

public import TrueFourCycleIndependentOffFreshNamedConeMass
public import BookPrivateCavitySameMStaticTrueDegreeGateSingleBranch
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_candidate_failure_named_branch (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (a : (degreeGateEdgeCatalog T).privateOffers e p)
    (x : ℝ × ((degreeGateEdgeCatalog T).PrivateTape d
        ((degreeGateEdgeCatalog T).left e a.1) (some a.1) ×
      (degreeGateEdgeCatalog T).PrivateTape d
        ((degreeGateEdgeCatalog T).right e a.1) (some a.1)))
    (hClock : ∀ q,C (degreeGateCatalogAddress T (d+1) e p ⟨a,q⟩)=
      offFreshNamedBranchFlatten (degreeGateEdgeCatalog T) d e a.1 x q) :
    degreeGateCandidateFailure T d e C s a.1 ↔
      x ∉ (degreeGateEdgeCatalog T).gatedHit d e a.1 s := by
  let K := degreeGateEdgeCatalog T
  have ha : a.1∈degreeGateFirstOffers T e p := degree_gate_edge_catalog_first T e p ▸ a.2
  have hb := (degree_gate_edge_catalog_children T e a.1 (mem_filter.mp ha).2.2).1
  have hc : C ([],a.1)=(x).1 := hClock none
  have hL := degree_gate_direct_private_tape_eq T d (K.left e a.1) (some a.1)
    (C∘degreeGatePrependCandidate [(a.1,K.left e a.1)]) (C ([],a.1)) (x).2.1
    (fun q=>hClock (some (.inl q)))
  have hR := degree_gate_direct_private_tape_eq T d (K.right e a.1) (some a.1)
    (C∘degreeGatePrependCandidate [(a.1,K.right e a.1)]) (C ([],a.1)) (x).2.2
    (fun q=>hClock (some (.inr q)))
  rw [hc] at hL hR
  unfold degreeGateCandidateFailure
  change _ ↔ ¬((x).1=0 ∨ ((0<(x).1 ∧ (x).1≤s) ∧
    K.gatedSurvives d (K.left e a.1) (some a.1) (x).1 (x).2.1 ∧
    K.gatedSurvives d (K.right e a.1) (some a.1) (x).1 (x).2.2))
  rw [hb,forall_mem_insert,hc]
  simp only [mem_singleton,forall_eq,and_assoc]
  exact not_congr (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr hL hR))))

#print axioms off_fresh_candidate_failure_named_branch
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

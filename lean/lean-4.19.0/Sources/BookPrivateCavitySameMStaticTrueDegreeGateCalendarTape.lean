module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectPrivate
public import BookPrivateCavitySameMStaticTrueDegreeGateCatalogEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_direct_private_tape_eq (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (x : (degreeGateEdgeCatalog T).PrivateTape d e p)
    (hClock : ∀ q,C (degreeGateCatalogAddress T d e p q)=
      (degreeGateEdgeCatalog T).flattenGatedTape d e p x q) :
    degreeGateDirectSurvives T d e p C s ↔ (degreeGateEdgeCatalog T).gatedSurvives d e p s x := by
  induction d generalizing e p C s with
  | zero => rfl
  | succ d ih =>
    let K := degreeGateEdgeCatalog T
    change K.PrivateTape (d+1) e p at x
    have hLocal (a : K.privateOffers e p) :
        (∀ r∈degreeGateFirstChildren e a.1, degreeGateDirectSurvives T d r (some a.1)
          (C∘degreeGatePrependCandidate [(a.1,r)]) (C ([],a.1))) ↔
        (K.gatedSurvives d (K.left e a.1) (some a.1) (x a).1 (x a).2.1 ∧
         K.gatedSurvives d (K.right e a.1) (some a.1) (x a).1 (x a).2.2) := by
      have ha : a.1∈degreeGateFirstOffers T e p := degree_gate_edge_catalog_first T e p ▸ a.2
      have hb := (degree_gate_edge_catalog_children T e a.1 (mem_filter.mp ha).2.2).1
      have hc : C ([],a.1)=(x a).1 := hClock ⟨a,none⟩
      have hL := ih (K.left e a.1) (some a.1)
        (C∘degreeGatePrependCandidate [(a.1,K.left e a.1)]) (C ([],a.1)) (x a).2.1
        (fun q=>hClock ⟨a,some (.inl q)⟩)
      have hR := ih (K.right e a.1) (some a.1)
        (C∘degreeGatePrependCandidate [(a.1,K.right e a.1)]) (C ([],a.1)) (x a).2.2
        (fun q=>hClock ⟨a,some (.inr q)⟩)
      rw [hc] at hL hR
      rw [hb,forall_mem_insert,hc]
      simp only [mem_singleton,forall_eq]
      exact and_congr hL hR
    unfold degreeGateDirectSurvives
    change _ ↔ K.gatedSurvives _ _ _ _ _
    simp only [Catalog.gatedSurvives, id_eq]
    constructor
    · intro HD a ha
      have ht : a.1∈degreeGateFirstOffers T e p := degree_gate_edge_catalog_first T e p ▸ a.2
      have hc : C ([],a.1)=(x a).1 := hClock ⟨a,none⟩
      apply HD a.1 ht
      rcases ha with h0|⟨hPos,hPair⟩
      · exact Or.inl (hc.trans h0)
      · exact Or.inr ⟨hc ▸ hPos.1,hc ▸ hPos.2,(hLocal a).mpr hPair⟩
    · intro HP t ht hHit
      let a : K.privateOffers e p := ⟨t,(degree_gate_edge_catalog_first T e p).symm ▸ ht⟩
      have hc : C ([],t)=(x a).1 := hClock ⟨a,none⟩
      apply HP a
      rcases hHit with h0|⟨hp,hs,hd⟩
      · exact Or.inl (hc.symm.trans h0)
      · exact Or.inr ⟨⟨hc ▸ hp,hc ▸ hs⟩,(hLocal a).mp hd⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointActualTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- With distinct original root labels, the positive-label deficit is
at most the number of positive births. Removing u=0,1 from the
nonminimal disjoint layout is therefore exact, not a pricing cutoff. -/
theorem off_native_chart_loss_le_positive_births
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (hUnique : degreeGateUniqueBirthTop C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (k : ℕ) (hRoot : C.φ 0≠C.φ 1)
    (hCut : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i ↔ i<k) :
    let X := (degreeGateAncestralBirths C hs e he).toFinset∪(degreeGateAncestralBirths C hs f hf).toFinset
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport X)
    U.card-(U.image C.φ).card ≤ (degreeGateResourceAddress C hs e he).length+
      ((degreeGateResourceAddress C hs f hf).length-k) := by
  intro X U
  have hAnc : DegreeGateAncestral X := by
    intro t ht
    rw [degree_gate_union_positive_support]
    exact (mem_union.mp ht).elim
      (fun ht=>mem_union_left _ ((degree_gate_ancestral_births_geom C hs e he).2.1 _ ht))
      (fun ht=>mem_union_right _ ((degree_gate_ancestral_births_geom C hs f hf).2.1 _ ht))
  have h01 : 0∈U ∧ 1∈U := by
    change 0∈degreeGateEdgeVertices (degreeGatePositiveSupport X) ∧
      1∈degreeGateEdgeVertices (degreeGatePositiveSupport X)
    rw [degree_gate_ancestral_vertices_eq _ hAnc]
    simp
  have hPair : ({C.φ 0,C.φ 1} : Finset ℕ)⊆U.image C.φ := by
    intro x hx
    rcases (mem_insert.mp hx) with rfl|hx
    · exact mem_image_of_mem _ h01.1
    · have h := mem_singleton.mp hx
      subst x
      exact mem_image_of_mem _ h01.2
  have hC : 2≤(U.image C.φ).card := by simpa [hRoot] using (card_le_card hPair)
  have hN := off_native_chart_fork_support_card C hs hUnique T hT e f he hf k hCut
  change U.card=_ at hN
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

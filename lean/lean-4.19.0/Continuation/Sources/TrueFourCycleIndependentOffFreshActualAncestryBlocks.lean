module

public import TrueFourCycleIndependentOffFreshActualAncestryIntersection
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The native height filters and raw cut determine three disjoint
formal birth blocks. All knots occur once even when their painted
endpoint is shared by the two arms. -/
theorem off_fresh_actual_ancestry_height_blocks
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph) (k : ℕ)
    (hCut : ∀ i, DegreeGateSharedIndex (degreeGateResourceAddress S hs e he)
      (degreeGateResourceAddress S hs f hf) i ↔ i<k) :
    let L := (degreeGateAncestralBirths S hs e he).toFinset
    let R := (degreeGateAncestralBirths S hs f hf).toFinset
    let J := L.filter (fun o => (degreeGateCandidateCode S hs o).1.length < k)
    let A := L \ J
    let B := R \ J
    L∪R=J∪A∪B ∧ Disjoint J A ∧ Disjoint J B ∧ Disjoint A B := by
  intro L R J A B
  have hInt : L∩R=J := off_fresh_actual_ancestry_intersection_eq S hs e f he hf k hCut
  have hMem (o : Offer) : o∈J ↔ o∈L ∧ o∈R := by rw [←hInt,Finset.mem_inter]
  have hEq : L∪R=J∪A∪B := by
    ext o
    simp only [A,B,Finset.mem_union,Finset.mem_sdiff,hMem]
    tauto
  refine ⟨hEq,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro o ho hA
    exact (Finset.mem_sdiff.mp hA).2 ho
  · apply Finset.disjoint_left.mpr
    intro o ho hB
    exact (Finset.mem_sdiff.mp hB).2 ho
  · apply Finset.disjoint_left.mpr
    intro o hA hB
    obtain ⟨hL,hJ⟩ := Finset.mem_sdiff.mp hA
    exact hJ ((hMem o).mpr ⟨hL,(Finset.mem_sdiff.mp hB).1⟩)

#print axioms off_fresh_actual_ancestry_height_blocks
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

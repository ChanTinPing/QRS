module

public import TrueFourCycleIndependentOffFreshActualForkHeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_dropped_formal_ancestor_has_height
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) (k : ℕ) (t : Offer)
    (ht : t∈(degreeGateAncestralBirths S hs e he).drop k) :
    k≤(degreeGateCandidateCode S hs t).1.length := by
  let L := degreeGateAncestralBirths S hs e he
  let W := degreeGateResourceAddress S hs e he
  obtain ⟨i,hi,hEq⟩ := List.getElem_of_mem ht
  have hiL : k+i<L.length := by
    change i<(L.drop k).length at hi
    rw [List.length_drop] at hi
    omega
  have hiW : k+i<W.length := by
    rw [←off_fresh_actual_ancestor_length_eq_word S hs e he]
    exact hiL
  have hBirth : L[k+i]=t := by simpa only [List.getElem_drop] using hEq
  have hCode := off_fresh_actual_indexed_ancestor_code S hs e he (k+i) hiL hiW
  change degreeGateCandidateCode S hs L[k+i]=degreeGateAncestorAt W ⟨k+i,hiW⟩ at hCode
  rw [hBirth] at hCode
  change k≤(degreeGateCandidateCode S hs t).1.length
  rw [hCode,degree_gate_ancestor_at_length]
  change k≤k+i
  omega

/-- The two actual outward birth lists are disjoint. The formal
top that is retained on both sides has to be in the already
shared trunk or root, never a reused paint mistaken for a birth. -/
theorem off_fresh_actual_outward_birth_lists_disjoint
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph) (k : ℕ)
    (hCut : ∀ i, DegreeGateSharedIndex (degreeGateResourceAddress S hs e he)
      (degreeGateResourceAddress S hs f hf) i ↔ i<k) :
    ((degreeGateAncestralBirths S hs e he).drop k).Disjoint
      ((degreeGateAncestralBirths S hs f hf).drop k) := by
  apply List.disjoint_left.mpr
  intro t ht hf'
  have hInter := off_fresh_actual_ancestry_intersection_eq S hs e f he hf k hCut
  have hL : t∈(degreeGateAncestralBirths S hs e he).toFinset :=
    List.mem_toFinset.mpr (List.mem_of_mem_drop ht)
  have hR : t∈(degreeGateAncestralBirths S hs f hf).toFinset :=
    List.mem_toFinset.mpr (List.mem_of_mem_drop hf')
  have hI := Finset.mem_inter.mpr ⟨hL,hR⟩
  dsimp only at hInter
  rw [hInter] at hI
  exact (Nat.not_lt_of_ge (off_fresh_dropped_formal_ancestor_has_height S hs e he k t ht))
    (Finset.mem_filter.mp hI).2

#print axioms off_fresh_actual_outward_birth_lists_disjoint
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

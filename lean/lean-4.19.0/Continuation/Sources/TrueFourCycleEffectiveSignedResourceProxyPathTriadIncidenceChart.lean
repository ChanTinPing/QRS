module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedRootPair
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- Equality of the ordered active physical resources identifies the
same actual seed and the same complementary passive resource.
This lets active and neutral projections have different centres
without identifying their role permutations. -/
theorem effective_proxy_ordered_face_pair_reconstruct
    {T S : Offer} {e f c d : Edge}
    (he : e∈faceEdges T) (hf : f∈faceEdges T)
    (he' : e∈faceEdges S) (hf' : f∈faceEdges S)
    (hNe : e≠f)
    (hc : c∈faceEdges T) (hd : d∈faceEdges S)
    (hc' : c≠e ∧ c≠f) (hd' : d≠e ∧ d≠f) :
    T=S ∧ c=d := by
  have hTS : T=S := offer_eq_of_verts_eq
    ((two_distinct_face_edges_cover_vertices he hf hNe).trans
      (two_distinct_face_edges_cover_vertices he' hf' hNe).symm)
  refine ⟨hTS,?_⟩
  subst S
  let F := faceEdges T
  have hF : F.card=3 := faceEdges_card T
  by_contra H
  have hD : ({e,f,c,d}:Finset Edge)⊆F := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    exacts [he,hf,hc,hd]
  have h1 : c∉({d}:Finset Edge) := by simpa using H
  have h2 : f∉({c,d}:Finset Edge) := by simp [hc'.2.symm,hd'.2.symm]
  have h3 : e∉({f,c,d}:Finset Edge) := by simp [hNe,hc'.1.symm,hd'.1.symm]
  have hX : ({e,f,c,d}:Finset Edge).card=4 := by
    rw [card_insert_of_not_mem h3,card_insert_of_not_mem h2,card_insert_of_not_mem h1,
      card_singleton]
  have h := card_le_card hD
  omega

#print axioms effective_proxy_ordered_face_pair_reconstruct
end
end JSP960.TrueFourCycle

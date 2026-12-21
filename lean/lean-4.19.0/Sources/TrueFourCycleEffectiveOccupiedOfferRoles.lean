module

public import TrueFourCycleEffectiveOccupiedOfferInjection
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Matrix JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_oriented_role_triple (t : Offer) (root : Fin 3→{e // e∈faceEdges t})
    (hi : Function.Injective root) :
    ∃ u x y : ℕ, u≠x ∧ u≠y ∧ x≠y ∧
        ({u,x,y}:Finset ℕ)=effectiveOfferVertices t ∧
        (root 0).1=edge u x ∧ (root 1).1=edge u y ∧ (root 2).1=edge x y := by
  have hAB := t.ab
  have hBC := t.bc
  have hAC := hAB.trans hBC
  have hRoot (j : Fin 3) :
      (root j).1=(t.a,t.b) ∨ (root j).1=(t.b,t.c) ∨ (root j).1=(t.a,t.c) := by
    have h := (root j).2
    simpa [faceEdges,Offer.edges] using h
  have hNe (j k : Fin 3) (hjk : j≠k) : (root j).1≠(root k).1 :=
    fun h=>hjk (hi (Subtype.ext h))
  have h01 := hNe 0 1 (by decide)
  have h02 := hNe 0 2 (by decide)
  have h12 := hNe 1 2 (by decide)
  have hab := ne_of_lt hAB
  have hbc := ne_of_lt hBC
  have hac := ne_of_lt hAC
  have hComm : edge t.b t.a=(t.a,t.b) := by rw [edge_comm,edge_of_le hAB.le]
  have hComm' : edge t.c t.b=(t.b,t.c) := by rw [edge_comm,edge_of_le hBC.le]
  have hComm'' : edge t.c t.a=(t.a,t.c) := by rw [edge_comm,edge_of_le hAC.le]
  rcases hRoot 0 with h0|h0|h0 <;> rcases hRoot 1 with h1|h1|h1 <;>
    rcases hRoot 2 with h2|h2|h2 <;>
    try solve | exact False.elim (h01 (h0.trans h1.symm))
              | exact False.elim (h02 (h0.trans h2.symm))
              | exact False.elim (h12 (h1.trans h2.symm))
  · refine ⟨t.b,t.a,t.c,hab.symm,hbc,hac,?_,?_,?_,?_⟩
    all_goals simp [effectiveOfferVertices,Finset.insert_comm,h0,h1,h2,hComm,edge_of_le hAB.le,
      edge_of_le hBC.le,edge_of_le hAC.le]
  · refine ⟨t.a,t.b,t.c,hab,hac,hbc,rfl,?_,?_,?_⟩
    all_goals simp [h0,h1,h2,edge_of_le hAB.le,edge_of_le hBC.le,edge_of_le hAC.le]
  · refine ⟨t.b,t.c,t.a,hbc,hab.symm,hac.symm,?_,?_,?_,?_⟩
    all_goals simp [effectiveOfferVertices,Finset.insert_comm,h0,h1,h2,hComm,hComm'',
      edge_of_le hAB.le,edge_of_le hBC.le,edge_of_le hAC.le]
    ext z; simp [effectiveOfferVertices,or_comm,or_left_comm,or_assoc]
  · refine ⟨t.c,t.b,t.a,hbc.symm,hac.symm,hab.symm,?_,?_,?_,?_⟩
    all_goals simp [effectiveOfferVertices,Finset.insert_comm,h0,h1,h2,hComm,hComm',hComm'']
    ext z; simp [effectiveOfferVertices,or_comm,or_left_comm,or_assoc]
  · refine ⟨t.a,t.c,t.b,hac,hab,hbc.symm,?_,?_,?_,?_⟩
    all_goals simp [effectiveOfferVertices,Finset.insert_comm,h0,h1,h2,hComm',
      edge_of_le hAB.le,edge_of_le hBC.le,edge_of_le hAC.le]
    ext z; simp [effectiveOfferVertices,or_comm,or_left_comm,or_assoc]
  · refine ⟨t.c,t.a,t.b,hac.symm,hbc.symm,hab,?_,?_,?_,?_⟩
    all_goals simp [effectiveOfferVertices,Finset.insert_comm,h0,h1,h2,hComm',hComm'',
      edge_of_le hAB.le]
    ext z; simp [effectiveOfferVertices,or_comm,or_left_comm,or_assoc]

theorem effective_oriented_offer_occupied_label (g : Graph) (t : Offer) (ht : Eligible g t)
    (root : Fin 3→{e // e∈faceEdges t}) (hi : Function.Injective root) :
    ∃ q : EffectiveOccupiedTriangleLabels g,
      effectiveOfferVertices t={q.1.1,q.2.1.1,q.2.1.2} ∧
      (root 0).1=edge q.1.1 q.2.1.1 ∧
      (root 1).1=edge q.1.1 q.2.1.2 ∧
      (root 2).1=edge q.2.1.1 q.2.1.2 := by
  obtain ⟨u,x,y,hux,_,hxy,hSet,ha,hb,hc⟩ := effective_oriented_role_triple t root hi
  have hE (j : Fin 3) : (root j).1∈g.toFinset :=
    List.mem_toFinset.mpr (eligible_iff_edges.mp ht _ (mem_faceEdges.mp (root j).2))
  have h1 : edge u x∈g.toFinset := ha ▸ hE 0
  have hu : u∈graphEndpoints g := by
    change u∈g.toFinset.image Prod.fst ∪ g.toFinset.image Prod.snd
    rcases effective_endpointOf_canonical_leg u x with he|he
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h1,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h1,he⟩)
  exact ⟨⟨⟨u,hu⟩,⟨(x,y),⟨hxy,h1,hb ▸ hE 1,hc ▸ hE 2⟩⟩⟩,hSet.symm,ha,hb,hc⟩

#print axioms effective_oriented_offer_occupied_label
end
end JSP960.TrueFourCycle


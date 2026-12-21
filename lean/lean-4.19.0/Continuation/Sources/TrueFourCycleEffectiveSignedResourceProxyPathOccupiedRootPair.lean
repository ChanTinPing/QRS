module

public import TrueFourCycleEffectivePhysicalStarMatrix
public import TrueFourCycleNativeTetraNamedSeed
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- Each actual distinguished ordered pair of triangle resources
selects the corresponding oriented occupied entry of exactly one
star (the common endpoint). The closure is a third *actual* resource. -/
theorem effective_proxy_oriented_face_pair_is_occupied
    (g : Graph) (T : Offer) (hT : Eligible g T)
    (e f : CutEdge g) (he : e.val∈faceEdges T) (hf : f.val∈faceEdges T)
    (hNe : e.val≠f.val) (D : ℝ) :
    ∃ (u : GraphVertex g) (x y : effectivePhysicalSpoke g u),
      x.val=e ∧ y.val=f ∧
      effectivePhysicalLink g u D x y=D⁻¹ ∧
      edge (offEndpoint u.val e.val) (offEndpoint u.val f.val)∈faceEdges T := by
  have H : ∃ u : ℕ,endpointOf e.val u ∧ endpointOf f.val u ∧
      offEndpoint u e.val≠offEndpoint u f.val ∧
      edge (offEndpoint u e.val) (offEndpoint u f.val)∈faceEdges T := by
    have hab := T.ab
    have hbc := T.bc
    have hac := hab.trans hbc
    have h_ab := Nat.ne_of_lt hab
    have h_bc := Nat.ne_of_lt hbc
    have h_ac := Nat.ne_of_lt hac
    have he' := he
    have hf' := hf
    rw [mem_faceEdges,Offer.edges] at he' hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he' hf'
    rcases he' with he'|he'|he' <;> rcases hf' with hf'|hf'|hf'
    all_goals try exact False.elim (hNe (he'.trans hf'.symm))
    all_goals rw [he',hf']
    · exact ⟨T.b,by simp [endpointOf,offEndpoint,edge,h_ab,h_bc,h_ac,h_ab.symm,h_bc.symm,h_ac.symm,
          min_eq_left hab.le,max_eq_right hab.le,min_eq_left hbc.le,max_eq_right hbc.le,
          min_eq_left hac.le,max_eq_right hac.le,min_eq_right hab.le,max_eq_left hab.le,
          min_eq_right hbc.le,max_eq_left hbc.le,min_eq_right hac.le,max_eq_left hac.le,
          faceEdges,Offer.edges]⟩
    · exact ⟨T.a,by simp [endpointOf,offEndpoint,edge,h_ab,h_bc,h_ac,h_ab.symm,h_bc.symm,h_ac.symm,
          min_eq_left hab.le,max_eq_right hab.le,min_eq_left hbc.le,max_eq_right hbc.le,
          min_eq_left hac.le,max_eq_right hac.le,min_eq_right hab.le,max_eq_left hab.le,
          min_eq_right hbc.le,max_eq_left hbc.le,min_eq_right hac.le,max_eq_left hac.le,
          faceEdges,Offer.edges]⟩
    · exact ⟨T.b,by simp [endpointOf,offEndpoint,edge,h_ab,h_bc,h_ac,h_ab.symm,h_bc.symm,h_ac.symm,
          min_eq_left hab.le,max_eq_right hab.le,min_eq_left hbc.le,max_eq_right hbc.le,
          min_eq_left hac.le,max_eq_right hac.le,min_eq_right hab.le,max_eq_left hab.le,
          min_eq_right hbc.le,max_eq_left hbc.le,min_eq_right hac.le,max_eq_left hac.le,
          faceEdges,Offer.edges]⟩
    · exact ⟨T.c,by simp [endpointOf,offEndpoint,edge,h_ab,h_bc,h_ac,h_ab.symm,h_bc.symm,h_ac.symm,
          min_eq_left hab.le,max_eq_right hab.le,min_eq_left hbc.le,max_eq_right hbc.le,
          min_eq_left hac.le,max_eq_right hac.le,min_eq_right hab.le,max_eq_left hab.le,
          min_eq_right hbc.le,max_eq_left hbc.le,min_eq_right hac.le,max_eq_left hac.le,
          faceEdges,Offer.edges]⟩
    · exact ⟨T.a,by simp [endpointOf,offEndpoint,edge,h_ab,h_bc,h_ac,h_ab.symm,h_bc.symm,h_ac.symm,
          min_eq_left hab.le,max_eq_right hab.le,min_eq_left hbc.le,max_eq_right hbc.le,
          min_eq_left hac.le,max_eq_right hac.le,min_eq_right hab.le,max_eq_left hab.le,
          min_eq_right hbc.le,max_eq_left hbc.le,min_eq_right hac.le,max_eq_left hac.le,
          faceEdges,Offer.edges]⟩
    · exact ⟨T.c,by simp [endpointOf,offEndpoint,edge,h_ab,h_bc,h_ac,h_ab.symm,h_bc.symm,h_ac.symm,
          min_eq_left hab.le,max_eq_right hab.le,min_eq_left hbc.le,max_eq_right hbc.le,
          min_eq_left hac.le,max_eq_right hac.le,min_eq_right hab.le,max_eq_left hab.le,
          min_eq_right hbc.le,max_eq_left hbc.le,min_eq_right hac.le,max_eq_left hac.le,
          faceEdges,Offer.edges]⟩
  obtain ⟨z,hz₁,hz₂,hxy,hC⟩:=H
  have hG : z∈graphEndpoints g := by
    rcases hz₁ with hz|hz
    · rw [←hz]
      exact (graphLeft g e).property
    · rw [←hz]
      exact (graphRight g e).property
  let u : GraphVertex g := ⟨z,hG⟩
  let x : effectivePhysicalSpoke g u := ⟨e,hz₁⟩
  let y : effectivePhysicalSpoke g u := ⟨f,hz₂⟩
  refine ⟨u,x,y,rfl,rfl,?_,hC⟩
  have hC' : edge (offEndpoint z e.val) (offEndpoint z f.val)∈g.toFinset :=
    List.mem_toFinset.mpr ((eligible_iff_edges.mp hT) _ (mem_faceEdges.mp hC))
  unfold effectivePhysicalLink
  change (if _ then _ else _) = _
  rw [if_pos ⟨hxy,hC'⟩]

#print axioms effective_proxy_oriented_face_pair_is_occupied
end
end JSP960.TrueFourCycle

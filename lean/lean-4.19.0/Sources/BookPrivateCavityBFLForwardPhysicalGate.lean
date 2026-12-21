module

public import BookPrivateCavityBFLForwardEigenmix
public import BookPrivateCavityWheelTraceBridge
public import BookPrivateCavityBFLForwardActualGuard
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def physicalBFLGate (g : Graph) (u : GraphVertex g) (v : ℕ) : Finset (CutEdge g) := by
  classical
  exact Finset.univ.filter (fun e => endpointOf e.1 u.val ∧
    edge (offEndpoint u.val e.1) v ∈ g)

noncomputable local instance (g : Graph) (os : Finset Offer)
    (hw : ∀ t ∈ os, Eligible g t) (u : GraphVertex g) :
    DecidableRel (linkRelation g os hw u) := fun _ _ => Classical.propDecidable _

theorem actual_BFL_gate_pin_estimate (g : Graph) (os : Finset Offer)
    (hw : ∀ t∈os,Eligible g t) (u : GraphVertex g) (v : ℕ) (p : CutEdge g)
    (D ell beta : ℝ) (x : EuclideanSpace ℝ (CutEdge g)) (hx : ‖x‖=1)
    (hMode : localLinkOp (physicalTransition g os hw D)
      (graphLeft g) (graphRight g) u x = ell • x)
    (hB : ‖localLinkOp (physicalTransition g os hw D)
      (graphLeft g) (graphRight g) u - ell • averageProjection x‖ ≤ beta)
    (k : ℕ) :
    let S := physicalBFLGate g u v;
    |(D⁻¹)^(k+1)*(∑ j∈S, (closedWalkCone (linkRelation g os hw u) (k+1) p j : ℝ)) -
      ell^(k+1)*x p*(∑ j∈S,x j)| ≤ beta^(k+1)*Real.sqrt S.card :=
  gate_to_pin_normalized_entry (linkRelation g os hw u) _
    (physical_link_symmetric g os hw D u) x hx hMode hB
    (physicalLink_entry g os hw D u) (physicalBFLGate g u v) p k

theorem physicalBFLGate_card_codegree {N : ℕ} (g : Graph) (u : GraphVertex g)
    (v : Fin N) (hu : u.val < N) (hUne : u.val ≠ v.val)
    (T : Finset Offer) (hT : ∀ t, t ∈ T ↔ faceVerts t ⊆ Finset.range N)
    (hg : ∀ e ∈ g, e.1 < e.2 ∧ e.2 < N) :
    (physicalBFLGate g u v.val).card =
      (allPairWedges T g (canonicalEdge u.val v.val)).card := by
  classical
  let U : Fin N := ⟨u.val,hu⟩
  have hUV : U ≠ v := fun h => hUne (congrArg Fin.val h)
  rw [← bflHostNeighbors_inter_card_wedges g U v hUV T hT (fun e he => (hg e he).1)]
  let C := bflHostNeighbors g U ∩ bflHostNeighbors g v
  change (physicalBFLGate g u v.val).card = C.card
  have hOff (e : CutEdge g) : offEndpoint u.val e.1 < N := by
    have he := hg e.1 (List.mem_toFinset.mp e.2)
    unfold offEndpoint
    split
    · exact he.2
    · exact he.1.trans he.2
  let f (e : CutEdge g) : Fin N := ⟨offEndpoint u.val e.1,hOff e⟩
  refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
  · intro e he
    have h := he
    simp only [physicalBFLGate,Finset.mem_filter,Finset.mem_univ,true_and] at h
    have hRoot := star_edge_offEndpoint u.val e.1 (hg e.1 (List.mem_toFinset.mp e.2)).1 h.1
    have e1 : canonicalEdge u.val (f e).val ∈ g := by
      change edge u.val (offEndpoint u.val e.1) ∈ g
      rw [hRoot.1]
      exact List.mem_toFinset.mp e.2
    have e2 : canonicalEdge v.val (f e).val ∈ g := by
      change edge v.val (offEndpoint u.val e.1) ∈ g
      rw [edge_comm]
      exact h.2
    simpa [C,bflHostNeighbors] using And.intro e1 e2
  · intro e he f' hf' hh
    have he0 := he
    have hf0 := hf'
    simp only [physicalBFLGate,Finset.mem_filter,Finset.mem_univ,true_and] at he0 hf0
    have heq := congrArg Fin.val hh
    change offEndpoint u.val e.1 = offEndpoint u.val f'.1 at heq
    apply Subtype.ext
    rw [← (star_edge_offEndpoint u.val e.1 (hg e.1 (List.mem_toFinset.mp e.2)).1 he0.1).1,
      ← (star_edge_offEndpoint u.val f'.1 (hg f'.1 (List.mem_toFinset.mp f'.2)).1 hf0.1).1,heq]
  · intro j hj
    simp only [C,bflHostNeighbors,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,
      true_and] at hj
    have h₁ : edge u.val j.val ∈ g := hj.1
    have h₂ : edge j.val v.val ∈ g := by rw [edge_comm]; exact hj.2
    let e : CutEdge g := ⟨edge u.val j.val,List.mem_toFinset.mpr h₁⟩
    have hne : u.val ≠ j.val := by
      intro eq
      have h := (hg _ h₁).1
      simp [edge,eq] at h
    have hft : f e = j := Fin.ext (offEndpoint_of_spoke _ _ hne)
    have he : e ∈ physicalBFLGate g u v.val := by
      simp only [physicalBFLGate,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨spoke_endpoint _ _,(offEndpoint_of_spoke _ _ hne).symm ▸ h₂⟩
    exact ⟨e,he,hft⟩

end JSP960.BookPrivateCavity


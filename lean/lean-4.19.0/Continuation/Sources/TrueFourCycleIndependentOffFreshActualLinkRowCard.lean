module

public import TrueFourCycleIndependentOffFreshActualSpokeLink
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Matrix
noncomputable section

/-- The physical link row is the exact live candidate row of the
retained spoke. A third label chooses one real triangle, without
multiplicity from the two possible child edges. -/
theorem off_fresh_physical_link_row_card_eq {G : Graph} (u : GraphVertex G)
    (hsort : ∀ e∈G.toFinset,e.1<e.2)
    (T : Finset Offer) (hLive : ∀ τ∈T,Eligible G τ) (hComplete : ∀ τ,Eligible G τ→τ∈T)
    (e : effectivePhysicalSpoke G u) :
    (Finset.univ.filter (offFreshSpokePhysicalLink G u e)).card=
      (T.filter (fun τ=>e.1.1∈τ.edges)).card := by
  let E := offFreshSpokeNeighborEquiv G u hsort
  let a := u.1
  let x := (E e).1
  let R := Finset.univ.filter (offFreshSpokePhysicalLink G u e)
  let Q := T.filter (fun τ=>e.1.1∈τ.edges)
  have hE : canonicalEdge a x=e.1.1 :=
    (star_edge_offEndpoint _ _ (hsort e.1.1 e.1.2) e.2).1
  have hIn (f : effectivePhysicalSpoke G u) (hf : f∈R) :
      offFreshPhysicalLink G a x (E f).1 :=
    (off_fresh_spoke_link_is_live_neighbor_link G u hsort e f).mp (Finset.mem_filter.mp hf).2
  let base : Offer := ⟨0,1,2,by decide,by decide⟩
  let φ (f : effectivePhysicalSpoke G u) := offFreshTotalFace a base x (E f).1
  have hPhi (f : effectivePhysicalSpoke G u) (hf : f∈R) :
      φ f∈Q ∧ degreeGateThird (canonicalEdge a x) (φ f)=(E f).1 := by
    have h := hIn f hf
    unfold φ
    rw [off_fresh_total_face_of_link G a _ x (E f).1 h]
    have hMem := off_fresh_face_in_live_roster G T hComplete a x (E f).1 h
    have hExact := off_fresh_face_exact a x (E f).1 h.2.1.symm h.2.2.1.symm h.1
    refine ⟨Finset.mem_filter.mpr ⟨hMem.1,?_⟩,hExact.2.1⟩
    rw [←hE]
    exact hMem.2.1
  have hInject : Set.InjOn φ (↑R : Set (effectivePhysicalSpoke G u)) := by
    intro f hf g hg hfg
    apply E.injective
    apply Subtype.ext
    rw [←(hPhi f hf).2,←(hPhi g hg).2,hfg]
  have hImage : R.image φ=Q := by
    apply Finset.Subset.antisymm
    · intro τ hτ
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hτ
      exact (hPhi f hf).1
    · intro τ hτ
      obtain ⟨hτT,hτE⟩ := Finset.mem_filter.mp hτ
      rw [←hE] at hτE
      let z := degreeGateThird (canonicalEdge a x) τ
      have hKids : τ.edges.toFinset.erase (canonicalEdge a x) =
          {canonicalEdge a z,canonicalEdge x z} :=
        degree_gate_ordered_pair_children (a,x) τ hτE
      have haz : canonicalEdge a z∈τ.edges := by
        apply List.mem_toFinset.mp
        apply Finset.mem_of_mem_erase (a:=canonicalEdge a x)
        rw [hKids]
        simp [z]
      have hxz : canonicalEdge x z∈τ.edges := by
        apply List.mem_toFinset.mp
        apply Finset.mem_of_mem_erase (a:=canonicalEdge a x)
        rw [hKids]
        simp [z]
      have hZ : z≠a ∧ z≠x := by
          by_cases hax : a≤x
          · simpa [canonicalEdge,min_eq_left hax,max_eq_right hax,z]
              using And.intro (degree_gate_third_desc _ τ hτE).1 (degree_gate_third_desc _ τ hτE).2.1
          · have hxa : x≤a := le_of_lt (lt_of_not_ge hax)
            simpa [canonicalEdge,min_eq_right hxa,max_eq_left hxa,z]
              using And.intro (degree_gate_third_desc _ τ hτE).2.1 (degree_gate_third_desc _ τ hτE).1
      have hEl := eligible_iff_edges.mp (hLive τ hτT)
      let v : OffFreshPhysicalNeighbor G u := ⟨z,hZ.1,List.mem_toFinset.mpr (hEl _ haz)⟩
      let f := E.symm v
      have hz : (E f).1=z := congrArg (fun v : OffFreshPhysicalNeighbor G u=>v.1) (E.apply_symm_apply v)
      have hLink : offFreshPhysicalLink G a x (E f).1 := by
        rw [hz]
        exact ⟨hZ.2.symm,(E e).2.1,hZ.1,(E e).2.2,
          List.mem_toFinset.mpr (hEl _ haz),List.mem_toFinset.mpr (hEl _ hxz)⟩
      have hFR : f∈R :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(off_fresh_spoke_link_is_live_neighbor_link G u hsort e f).mpr hLink⟩
      refine Finset.mem_image.mpr ⟨f,hFR,?_⟩
      have hp := (Finset.mem_filter.mp (hPhi f hFR).1).2
      rw [←hE] at hp
      exact degree_gate_offer_third_injective _ _ _ hp hτE ((hPhi f hFR).2.trans hz)
  change R.card=Q.card
  rw [←hImage,Finset.card_image_of_injOn hInject]

#print axioms off_fresh_physical_link_row_card_eq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

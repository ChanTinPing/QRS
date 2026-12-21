module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldRerootAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

private theorem off_short_old_other_expose (e : Edge) (x : ℕ)
    (hx : x∈offExposeEndpoints e) : offExposeEndpoints e={x,offShortFormalOther x e} := by
  simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with hx|hx
  · simp [offExposeEndpoints,offShortFormalOther,hx]
  · subst x
    by_cases h : e.2=e.1
    · simp [offExposeEndpoints,offShortFormalOther,h]
    · simp [offExposeEndpoints,offShortFormalOther,h,Finset.pair_comm]

private theorem off_short_old_distinct_expose_paints
    (C : DegreeGateCoverChart) (t : Offer) (ht : t∈C.roster) :
    C.φ t.a≠C.φ t.b := by
  have he : edge (C.φ t.a) (C.φ t.b)∈faceEdges (C.physical t) := by
    rw [faceEdges,←C.label t ht]
    exact Finset.mem_image_of_mem (degreeGatePaintEdge C.φ) (show (t.a,t.b)∈t.edges.toFinset by simp [Offer.edges])
  exact (edge_mem_faceEdges_iff.mp he).2.2

/-- Ordered terminal witness for the actual two chosen arms. b is
the left non-anchor terminal label and c the right one. Their
images agree; only their formal slots are different. -/
theorem off_short_old_ordered_formal_terminals
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (hNe : offExposeEndpoints (degreeGateBirthParent t)≠
      offExposeEndpoints (degreeGateBirthParent u))
    (hShare : ((offExposeEndpoints (degreeGateBirthParent t))∩
      (offExposeEndpoints (degreeGateBirthParent u))).Nonempty)
    (hEqual : (offExposeEndpoints (degreeGateBirthParent t)).image C.φ=
      (offExposeEndpoints (degreeGateBirthParent u)).image C.φ) :
    let U := offShortFormalPairSupport C hs t u ht hu
    ∃ x : ℕ, let b := offShortFormalOther x (degreeGateBirthParent t)
      let c := offShortFormalOther x (degreeGateBirthParent u)
      offExposeEndpoints (degreeGateBirthParent t)={x,b} ∧
      offExposeEndpoints (degreeGateBirthParent u)={x,c} ∧
      x∈U ∧ b∈U ∧ c∈U ∧ b≠c ∧ C.φ b=C.φ c ∧ C.φ x≠C.φ b := by
  intro U
  obtain ⟨x,hx⟩ := hShare
  obtain ⟨hxL,hxR⟩ := Finset.mem_inter.mp hx
  let b := offShortFormalOther x (degreeGateBirthParent t)
  let c := offShortFormalOther x (degreeGateBirthParent u)
  have hL := off_short_old_other_expose (degreeGateBirthParent t) x hxL
  have hR := off_short_old_other_expose (degreeGateBirthParent u) x hxR
  have hbc : b≠c := by
    intro he
    apply hNe
    rw [hL,hR]
    exact congrArg (fun i : ℕ=>({x,i}:Finset ℕ)) he
  have hXB : C.φ x≠C.φ b := by
    have hAB := off_short_old_distinct_expose_paints C t ht
    simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,
      Finset.mem_insert,Finset.mem_singleton] at hxL
    rcases hxL with rfl|rfl
    · simpa [b,offShortFormalOther,degreeGateBirthParent] using hAB
    · simpa [b,offShortFormalOther,degreeGateBirthParent,t.ab.ne.symm] using hAB.symm
  have hSame : C.φ b=C.φ c := by
    rw [hL,hR,Finset.image_insert,Finset.image_singleton,
      Finset.image_insert,Finset.image_singleton] at hEqual
    have hb : C.φ b∈({C.φ x,C.φ c}:Finset ℕ) := by rw [←hEqual]; simp [b]
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hb).resolve_left hXB.symm)
  have hSub := off_native_exposed_inside_positive_support C hs t u ht hu
  refine ⟨x,hL,hR,hSub (Finset.mem_union_left _ hxL),?_,?_,hbc,hSame,hXB⟩
  · apply hSub
    exact Finset.mem_union_left _ (hL.symm ▸ (by simp : b∈({x,b}:Finset ℕ)))
  · apply hSub
    exact Finset.mem_union_right _ (hR.symm ▸ (by simp : c∈({x,c}:Finset ℕ)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

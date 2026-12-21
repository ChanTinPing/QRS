module

public import TrueFourCycleIndependentOffShortTrueRootForkBoundary
public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedPack
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_short_root_fork_support_root
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster) :
    ({0,1}:Finset ℕ)⊆offShortFormalPairSupport C hs t u ht hu := by
  intro x hx
  unfold offShortFormalPairSupport degreeGateEdgeVertices
  exact mem_biUnion.mpr ⟨(0,1),by simp [degreeGatePositiveSupport],hx⟩

theorem off_short_root_fork_support_terminal
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster) :
    offExposeEndpoints (degreeGateBirthParent t)⊆offShortFormalPairSupport C hs t u ht hu := by
  intro x hx
  rcases off_short_actual_endpoint_birth_on_spine C hs (degreeGateBirthParent t)
    (C.live t ht).1 x hx with hx0|⟨b,hb,hxB⟩
  · exact off_short_root_fork_support_root C hs t u ht hu (by
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
  · unfold offShortFormalPairSupport degreeGateEdgeVertices
    refine mem_biUnion.mpr ⟨(b.a,b.c),?_ ,by simp [hxB]⟩
    unfold degreeGatePositiveSupport
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨b,mem_union_left _ (List.mem_toFinset.mpr hb),by simp⟩)

/-- The marked edge sets intersect because both are two-element
subsets of the *same literal* three-label offer. Injectivity of
the full positive footprint lifts this actual common endpoint
back into the one formal chart. -/
theorem off_short_root_fork_actual_terminal_anchor
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (hType : C.physical t=C.physical u)
    (hInj : Set.InjOn C.φ (↑(offShortFormalPairSupport C hs t u ht hu) : Set ℕ)) :
    ∃ x,x∈offExposeEndpoints (degreeGateBirthParent t) ∧
      x∈offExposeEndpoints (degreeGateBirthParent u) := by
  let E := offExposeEndpoints (degreeGateBirthParent t)
  let F := offExposeEndpoints (degreeGateBirthParent u)
  have hEt := off_short_root_fork_support_terminal C hs t u ht hu
  have hFt : F⊆offShortFormalPairSupport C hs t u ht hu := by
    simpa only [F,offShortFormalPairSupport,Finset.union_comm] using
      off_short_root_fork_support_terminal C hs u t hu ht
  have hSt (v : Offer) (hv : v∈C.roster) :
      (offExposeEndpoints (degreeGateBirthParent v)).image C.φ⊆faceVerts (C.physical v) := by
    have hE : edge (C.φ v.a) (C.φ v.b)∈faceEdges (C.physical v) := by
      rw [off_short_old_painted_sigma_edges C v hv]
      simp
    have ht := edge_mem_faceEdges_iff.mp hE
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact ht.1
    · exact ht.2.1
  have hE₂ : (E.image C.φ).card=2 := by
    have hE : E.card=2 := by simp [E,offExposeEndpoints,degreeGateBirthParent,t.ab.ne]
    rw [Finset.card_image_of_injOn (hInj.mono hEt),hE]
  have hF₂ : (F.image C.φ).card=2 := by
    have hF : F.card=2 := by simp [F,offExposeEndpoints,degreeGateBirthParent,u.ab.ne]
    rw [Finset.card_image_of_injOn (hInj.mono hFt),hF]
  have hU : (E.image C.φ∪F.image C.φ).card≤3 := by
    have hOther := hSt u hu
    rw [←hType] at hOther
    have hc := Finset.card_le_card (Finset.union_subset (hSt t ht) hOther)
    simpa only [faceVerts_card] using hc
  have hPos : 0<(E.image C.φ∩F.image C.φ).card := by
    have hh := Finset.card_union_add_card_inter (E.image C.φ) (F.image C.φ)
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hPos
  obtain ⟨hyE,hyF⟩ := mem_inter.mp hy
  obtain ⟨x,hx,hX⟩ := mem_image.mp hyE
  obtain ⟨w,hw,hW⟩ := mem_image.mp hyF
  have hEq : x=w := hInj (hEt hx) (hFt hw) (hX.trans hW.symm)
  exact ⟨x,hx,hEq ▸ hw⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffNativeDisjointEmpty
public import BookPrivateCavitySameMStaticTrueDegreeGateLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_native_birth_parent_card (t : Offer) :
    (offExposeEndpoints (degreeGateBirthParent t)).card=2 := by
  simp [offExposeEndpoints,degreeGateBirthParent,Finset.card_insert_of_not_mem,t.ab.ne]

theorem off_native_exposed_inside_positive_support
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let L := degreeGateAncestralBirths C hs e (C.live t ht).1
    let R := degreeGateAncestralBirths C hs f (C.live u hu).1
    offExposeEndpoints e ∪ offExposeEndpoints f ⊆
      degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset)) := by
  intro e f L R
  have hL : e∈degreeGatePositiveSupport L.toFinset :=
    (degree_gate_ancestral_births_geom C hs e (C.live t ht).1).2.2
  have hR : f∈degreeGatePositiveSupport R.toFinset :=
    (degree_gate_ancestral_births_geom C hs f (C.live u hu).1).2.2
  intro x hx
  unfold degreeGateEdgeVertices
  rw [degree_gate_union_positive_support]
  rcases Finset.mem_union.mp hx with hx|hx
  · exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_union_left _ hL,hx⟩
  · exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_union_right _ hR,hx⟩

/-- Physical face membership is read directly from the cover's
literal label equality, without matching the vertex order. -/
theorem off_native_type_contains_painted_parent
    (C : DegreeGateCoverChart) (t : Offer) (ht : t∈C.roster) :
    (offExposeEndpoints (degreeGateBirthParent t)).image C.φ ⊆
      ({(C.physical t).a,(C.physical t).b,(C.physical t).c}:Finset ℕ) := by
  let e := degreeGateBirthParent t
  have he : e∈t.edges.toFinset := by simp [e,degreeGateBirthParent,Offer.edges]
  have hPaint := Finset.mem_image_of_mem (degreeGatePaintEdge C.φ) he
  rw [C.label t ht] at hPaint
  have hVertices : offExposeEndpoints (degreeGatePaintEdge C.φ e) ⊆
      ({(C.physical t).a,(C.physical t).b,(C.physical t).c}:Finset ℕ) := by
    have hp : degreeGatePaintEdge C.φ e∈(C.physical t).edges :=
      List.mem_toFinset.mp hPaint
    simp only [Offer.edges,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with hp|hp|hp <;> rw [hp] <;> intro x hx <;>
      simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hx ⊢ <;> tauto
  apply Finset.Subset.trans _ hVertices
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have hz' : z=e.1 ∨ z=e.2 := by simpa [offExposeEndpoints] using hz
  change C.φ z ∈ offExposeEndpoints (canonicalEdge (C.φ e.1) (C.φ e.2))
  by_cases hOrd : C.φ e.1≤C.φ e.2
  · rcases hz' with rfl|rfl <;>
      simp [offExposeEndpoints,canonicalEdge,hOrd,min_eq_left hOrd,max_eq_right hOrd]
  · have hr := le_of_not_ge hOrd
    rcases hz' with rfl|rfl <;>
      simp [offExposeEndpoints,canonicalEdge,hOrd,min_eq_right hr,max_eq_left hr]

theorem off_native_common_type_injective_disjoint_zero
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (hSame : C.physical t=C.physical u) (tip k cutoff : ℕ) :
    offOriginalMarkedSector C hs t u ht hu tip k cutoff≠.injectiveDisjoint := by
  unfold offOriginalMarkedSector
  apply off_native_injective_disjoint_empty C hs t u (C.physical t) ht hu _ _ _ _
    (off_native_birth_parent_card t) (off_native_birth_parent_card u)
    (off_native_exposed_inside_positive_support C hs t u ht hu)
  rw [Finset.image_union]
  apply Finset.union_subset (off_native_type_contains_painted_parent C t ht)
  rw [hSame]
  exact off_native_type_contains_painted_parent C u hu

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

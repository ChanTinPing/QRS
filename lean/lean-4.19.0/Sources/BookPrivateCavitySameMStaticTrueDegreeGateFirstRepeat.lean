module

public import BookPrivateCavitySameMStaticTrueDegreeGateInjectiveSector
public import BookPrivateCavitySameMStaticTrueDegreeGatePositiveTop
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- A first physical repeat can identify at most one of its two child
edges with an older edge. If both were already present, the physical
triangle would fold back over the very same parent resource, which
the actual nonbacktracking cover forbids. -/
theorem degree_gate_first_repeat_new_spoke (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (hT : degreeGateTrianglesAreBirths s)
    (X : Finset Offer) (hX : X⊆s.roster)
    (hInj : Set.InjOn s.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)))
    (t : Offer) (ht : t∈s.roster) (hOld : t∉X)
    (hParent : degreeGateBirthParent t∈degreeGatePositiveSupport X) :
    let F := (degreeGatePositiveSupport X).image (degreeGatePaintEdge s.φ)
    degreeGatePaintEdge s.φ (t.a,t.c)∉F ∨ degreeGatePaintEdge s.φ (t.b,t.c)∉F := by
  intro F
  by_contra hNone
  push_neg at hNone
  let E := degreeGatePositiveSupport X
  have hSub := degree_gate_positive_support_sub s hs X hX
  have hOrd (r : Edge) (hr : r∈E) := (s.ord r (List.mem_toFinset.mp (hSub hr))).1
  have hAll : (s.physical t).edges.toFinset⊆F := by
    rw [←s.label t ht]
    intro r hr
    obtain ⟨r',hr',rfl⟩ := mem_image.mp hr
    have hE : r'=degreeGateBirthParent t ∨ r'=(t.b,t.c) ∨ r'=(t.a,t.c) := by
      simpa [Offer.edges,degreeGateBirthParent] using List.mem_toFinset.mp hr'
    rcases hE with rfl|rfl|rfl
    · exact mem_image_of_mem _ hParent
    · exact hNone.2
    · exact hNone.1
  obtain ⟨q,hQ,hProj⟩ := degree_gate_pullback_physical_triangle E s.φ hInj hOrd (s.physical t) hAll
  have hq := degree_gate_selected_triangles_born s hs hT X hX q hQ
  have hqR := hX hq
  have hPhys : s.physical q=s.physical t :=
    degree_gate_offer_eq_of_projected_edge_sets _ _ (s.label q hqR ▸ hProj)
  have he : degreeGateBirthParent t∈q.edges := by
    have hPr := mem_image_of_mem (degreeGatePaintEdge s.φ)
      (List.mem_toFinset.mpr (show degreeGateBirthParent t∈t.edges by simp [Offer.edges,degreeGateBirthParent]))
    rw [s.label t ht,←hProj] at hPr
    obtain ⟨r,hr,hEq⟩ := mem_image.mp hPr
    have hPaint := degree_gate_paint_injective_on_edges E s.φ hInj hOrd
    exact hPaint (hQ hr) hParent hEq ▸ List.mem_toFinset.mp hr
  have hqt := s.localUnique q hqR t ht hPhys
    ⟨degreeGateBirthParent t,he,by simp [Offer.edges,degreeGateBirthParent]⟩
  exact hOld (hqt ▸ hq)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

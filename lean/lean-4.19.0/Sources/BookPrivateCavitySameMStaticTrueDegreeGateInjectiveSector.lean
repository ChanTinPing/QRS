module

public import BookPrivateCavitySameMStaticTrueDegreeGateExtraEdge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_positive_support_sub (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (X : Finset Offer) (hX : X⊆s.roster) : degreeGatePositiveSupport X⊆s.graph.toFinset := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · exact List.mem_toFinset.mpr hs.root_mem
  · obtain ⟨q,hq,h⟩ := mem_biUnion.mp he
    rcases mem_insert.mp h with rfl|h
    · exact List.mem_toFinset.mpr (s.live q (hX hq)).2.2
    · rw [mem_singleton] at h
      subst e
      exact List.mem_toFinset.mpr (s.live q (hX hq)).2.1

theorem degree_gate_offer_eq_of_projected_edge_sets (u v : Offer)
    (h : u.edges.toFinset=v.edges.toFinset) : u=v := by
  have hA : (v.a,v.b)∈v.edges := by simp [Offer.edges]
  have hB : (v.a,v.c)∈v.edges := by simp [Offer.edges]
  have hNe : (v.a,v.b)≠(v.a,v.c) := fun he=>
    v.bc.ne (congrArg Prod.snd he)
  have hl : (v.a,v.b)∈u.edges := List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hA)
  have hr : (v.a,v.c)∈u.edges := List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hB)
  exact offer_eq_of_two_edges hNe hl hr hA hB

/-- Two distinct same-type marks cannot have their entire physical
triangle already present in an injectively labelled positive support.
If their two distinct focal edges are present, the third adjacency is
genuinely extra; there is no spurious third birth edge in this sector. -/
theorem degree_gate_injective_mark_requires_extra_edge (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (hT : degreeGateTrianglesAreBirths s)
    (X : Finset Offer) (hX : X⊆s.roster)
    (hInj : Set.InjOn s.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)))
    (u v τ : Offer) (hu : u∈s.roster) (hv : v∈s.roster) (hne : u≠v)
    (hU : s.physical u=τ) (hV : s.physical v=τ)
    (fu fv : Edge) (hfu : fu∈u.edges) (hfv : fv∈v.edges)
    (hFu : fu∈degreeGatePositiveSupport X) (hFv : fv∈degreeGatePositiveSupport X) :
    ∃ f∈τ.edges,f∉(degreeGatePositiveSupport X).image (degreeGatePaintEdge s.φ) := by
  let F := degreeGatePositiveSupport X
  have hSub := degree_gate_positive_support_sub s hs X hX
  have hOrd (r : Edge) (hr : r∈F) := (s.ord r (List.mem_toFinset.mp (hSub hr))).1
  by_contra hNo
  have hAll : τ.edges.toFinset⊆F.image (degreeGatePaintEdge s.φ) := by
    intro r hr
    by_contra hMiss
    exact hNo ⟨r,List.mem_toFinset.mp hr,hMiss⟩
  obtain ⟨q,hQ,hProjection⟩ := degree_gate_pullback_physical_triangle F s.φ hInj hOrd τ hAll
  have hqR := hX (degree_gate_selected_triangles_born s hs hT X hX q hQ)
  have hType : s.physical q=τ := degree_gate_offer_eq_of_projected_edge_sets _ _
    (s.label q hqR ▸ hProjection)
  have hPaint := degree_gate_paint_injective_on_edges F s.φ hInj hOrd
  have hTouch (t : Offer) (ht : t∈s.roster) (htType : s.physical t=τ)
      (r : Edge) (hr : r∈t.edges) (hrF : r∈F) : r∈q.edges := by
    have hPr := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr hr)
    rw [s.label t ht,htType,←hProjection] at hPr
    obtain ⟨r',hr',heq⟩ := mem_image.mp hPr
    exact hPaint (hQ hr') hrF heq ▸ List.mem_toFinset.mp hr'
  have huQ : u=q := s.localUnique u hu q hqR (hU.trans hType.symm) ⟨fu,hfu,hTouch u hu hU fu hfu hFu⟩
  have hvQ : v=q := s.localUnique v hv q hqR (hV.trans hType.symm) ⟨fv,hfv,hTouch v hv hV fv hfv hFv⟩
  exact hne (huQ.trans hvQ.symm)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

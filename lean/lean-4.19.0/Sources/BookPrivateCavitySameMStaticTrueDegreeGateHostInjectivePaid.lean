module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_offer_edge_vertices_covered (t : Offer) (e f g : Edge)
    (he : e∈t.edges) (hf : f∈t.edges) (hg : g∈t.edges) (hne : e≠f) :
    (g.1=e.1 ∨ g.1=e.2 ∨ g.1=f.1 ∨ g.1=f.2) ∧
      (g.2=e.1 ∨ g.2=e.2 ∨ g.2=f.1 ∨ g.2=f.2) := by
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he hf hg
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
    rcases hg with rfl|rfl|rfl <;> simp_all

theorem degree_gate_painted_vertex_lift (C : DegreeGateCoverChart) (F : Finset Edge)
    (e : Edge) (he : e∈F) :
    let U := degreeGateEdgeVertices F
    (degreeGatePaintEdge C.φ e).1∈U.image C.φ ∧
      (degreeGatePaintEdge C.φ e).2∈U.image C.φ := by
  intro U
  have h₁ : C.φ e.1∈U.image C.φ :=
    mem_image_of_mem _ (mem_biUnion.mpr ⟨e,he,by simp⟩)
  have h₂ : C.φ e.2∈U.image C.φ :=
    mem_image_of_mem _ (mem_biUnion.mpr ⟨e,he,by simp⟩)
  by_cases h : C.φ e.1≤C.φ e.2
  · simpa [degreeGatePaintEdge,canonicalEdge,min_eq_left h,max_eq_right h] using And.intro h₁ h₂
  · have hh := le_of_not_ge h
    simpa [degreeGatePaintEdge,canonicalEdge,min_eq_right hh,max_eq_left hh] using And.intro h₂ h₁

theorem degree_gate_injective_pair_paid_vertices (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hT : degreeGateTrianglesAreBirths C)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) :
    let A := degreeGateAncestralBirths C hs (degreeGateBirthParent m) (C.live m hm).1
    let B := degreeGateAncestralBirths C hs (degreeGateBirthParent n) (C.live n hn).1
    let F := degreeGatePositiveSupport (A.toFinset∪B.toFinset)
    let U := degreeGateEdgeVertices F
    Set.InjOn C.φ ↑U →
      degreeGatePaintEdge C.φ (degreeGateBirthParent m)≠
        degreeGatePaintEdge C.φ (degreeGateBirthParent n) ∧
      ∃ a∈U,∃ b∈U,a≠b ∧ canonicalEdge (C.φ a) (C.φ b)∈(C.physical m).edges ∧
        canonicalEdge (C.φ a) (C.φ b)∉F.image (degreeGatePaintEdge C.φ) := by
  intro A B F U hInj
  obtain ⟨hX,_,hM,hN⟩ := degree_gate_two_mark_positive_ancestry C hs m n hm hn
  let e := degreeGateBirthParent m
  let f := degreeGateBirthParent n
  have he : e∈m.edges := by simp [e,degreeGateBirthParent,Offer.edges]
  have hf : f∈n.edges := by simp [f,degreeGateBirthParent,Offer.edges]
  let E := degreeGatePaintEdge C.φ e
  let H := degreeGatePaintEdge C.φ f
  have hEH : E≠H := fun h =>
    degree_gate_equal_physical_two_foci_force_collision C hs _ hX m n hm hn hDistinct hType
      e f he hf hM hN h hInj
  obtain ⟨g,hG,hOutside⟩ := degree_gate_injective_mark_requires_extra_edge C hs hT _ hX hInj
    m n (C.physical m) hm hn hDistinct rfl hType.symm e f he hf hM hN
  have hEM : E∈(C.physical m).edges := by
    apply List.mem_toFinset.mp
    rw [←C.label m hm]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr he)
  have hHN : H∈(C.physical m).edges := by
    rw [hType]
    apply List.mem_toFinset.mp
    rw [←C.label n hn]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr hf)
  obtain ⟨hG1,hG2⟩ := degree_gate_offer_edge_vertices_covered (C.physical m) E H g hEM hHN hG hEH
  obtain ⟨hE1,hE2⟩ := degree_gate_painted_vertex_lift C F e hM
  obtain ⟨hH1,hH2⟩ := degree_gate_painted_vertex_lift C F f hN
  have hG1' : g.1∈U.image C.φ := by
    rcases hG1 with h|h|h|h <;> rw [h] <;> assumption
  have hG2' : g.2∈U.image C.φ := by
    rcases hG2 with h|h|h|h <;> rw [h] <;> assumption
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hG1'
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hG2'
  have hlt : g.1 < g.2 := by
    let p := C.physical m
    have HAB := p.ab
    have HBC := p.bc
    change g∈p.edges at hG
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hG
    rcases hG with rfl|rfl|rfl <;> first | exact HAB | exact HBC | exact HAB.trans HBC
  have hab : a≠b := by
    intro h
    exact hlt.ne (ha'.symm.trans ((congrArg C.φ h).trans hb'))
  have hEq : canonicalEdge (C.φ a) (C.φ b)=g := by
    rw [ha',hb']
    simp [canonicalEdge,min_eq_left hlt.le,max_eq_right hlt.le]
  exact ⟨hEH,a,ha,b,hb,hab,hEq.symm ▸ hG, hEq.symm ▸ hOutside⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

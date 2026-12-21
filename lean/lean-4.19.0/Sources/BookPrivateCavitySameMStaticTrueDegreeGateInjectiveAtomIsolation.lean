module

public import BookPrivateCavitySameMStaticTrueDegreeGateInjectiveSector
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedSingle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- In the injectively labelled pair sector, the only actual occurrences
of the common paid type that touch any resource of the entire positive
support are the two explicitly marked occurrences. This removes all
off-path type-atom factors without dividing by one minus the gate. -/
theorem degree_gate_injective_marks_unique_on_support (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (hT : degreeGateTrianglesAreBirths s)
    (X : Finset Offer) (hX : X⊆s.roster)
    (hInj : Set.InjOn s.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)))
    (u v τ : Offer) (hu : u∈s.roster) (hv : v∈s.roster) (hne : u≠v)
    (hU : s.physical u=τ) (hV : s.physical v=τ)
    (fu fv : Edge) (hfu : fu∈u.edges) (hfv : fv∈v.edges)
    (hFu : fu∈degreeGatePositiveSupport X) (hFv : fv∈degreeGatePositiveSupport X)
    (w : Offer) (hw : w∈s.roster) (hwτ : s.physical w=τ)
    (fw : Edge) (hfw : fw∈w.edges) (hFw : fw∈degreeGatePositiveSupport X) :
    w=u ∨ w=v := by
  let F := degreeGatePositiveSupport X
  let L := degreeGatePaintEdge s.φ
  have hSub := degree_gate_positive_support_sub s hs X hX
  have hOrd (r : Edge) (hr : r∈F) := (s.ord r (List.mem_toFinset.mp (hSub hr))).1
  have hPaint := degree_gate_paint_injective_on_edges F s.φ hInj hOrd
  have hUV : fu≠fv := by
    intro h
    exact hne (s.localUnique u hu v hv (hU.trans hV.symm) ⟨fu,hfu,h.symm ▸ hfv⟩)
  have hL : L fu≠L fv := fun h=>hUV (hPaint hFu hFv h)
  have hτ (q : Offer) (hq : q∈s.roster) (hType : s.physical q=τ) (f : Edge) (hf : f∈q.edges) :
      L f∈τ.edges.toFinset := by
    have h := mem_image_of_mem L (List.mem_toFinset.mpr hf)
    rwa [s.label q hq,hType] at h
  by_cases hWU : L fw=L fu
  · exact Or.inl (s.localUnique w hw u hu (hwτ.trans hU.symm)
      ⟨fw,hfw,(hPaint hFw hFu hWU).symm ▸ hfu⟩)
  by_cases hWV : L fw=L fv
  · exact Or.inr (s.localUnique w hw v hv (hwτ.trans hV.symm)
      ⟨fw,hfw,(hPaint hFw hFv hWV).symm ▸ hfv⟩)
  have hTri : ({L fw,L fu,L fv} : Finset Edge)⊆τ.edges.toFinset := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hτ w hw hwτ fw hfw
    · exact hτ u hu hU fu hfu
    · exact hτ v hv hV fv hfv
  have hCard : ({L fw,L fu,L fv} : Finset Edge).card=τ.edges.toFinset.card := by
    rw [degree_gate_offer_card τ,card_insert_of_not_mem,card_insert_of_not_mem,card_singleton]
    · simpa only [mem_singleton] using hL
    · simpa only [mem_insert,mem_singleton,not_or] using And.intro hWU hWV
  have hEq : ({L fw,L fu,L fv} : Finset Edge)=τ.edges.toFinset :=
    eq_of_subset_of_card_le hTri hCard.ge
  obtain ⟨z,hz,hExtra⟩ := degree_gate_injective_mark_requires_extra_edge s hs hT X hX hInj
    u v τ hu hv hne hU hV fu fv hfu hfv hFu hFv
  have hz' : z∈({L fw,L fu,L fv} : Finset Edge) :=
    hEq.symm ▸ List.mem_toFinset.mpr hz
  simp only [mem_insert,mem_singleton] at hz'
  rcases hz' with rfl|rfl|rfl
  · exact False.elim (hExtra (mem_image_of_mem L hFw))
  · exact False.elim (hExtra (mem_image_of_mem L hFu))
  · exact False.elim (hExtra (mem_image_of_mem L hFv))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

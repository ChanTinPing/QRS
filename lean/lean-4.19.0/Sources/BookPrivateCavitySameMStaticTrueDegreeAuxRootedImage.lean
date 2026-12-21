module

public import BookPrivateCavitySameMStaticTrueDegreeAuxRootedGeometry
public import RemovalTerminalLawEarlyTrackingBFLMomentOuterPin
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical
noncomputable section

def degreeAuxPaint (F : Finset (ℕ×ℕ)) (f : ℕ→ℕ) : Finset Edge :=
  F.image fun e=>canonicalEdge (f e.1) (f e.2)

/-- No artificial orientation assumption is made on physical labels:
either endpoint order of an intersecting edge locates its two old
vertices. The parent order concerns the template labels only. -/
theorem degree_aux_rooted_image_overlap
    (E X P : Finset (ℕ×ℕ)) (S W : Finset ℕ) (f g : ℕ→ℕ)
    (h0 : 0∈S) (hOrd : ∀ e∈E,e.1<e.2) (hXOrd : ∀ e∈X,e.1<e.2)
    (hPar : ∀ j,(degreeAuxIncoming E j).card≤2) (hX : X.card≤1)
    (hW : ∀ e∈P,f e.1∈W ∧ f e.2∈W)
    (hS : ∀ e∈E∪X,(g e.1∈W → e.1∈S) ∧ (g e.2∈W → e.2∈S)) :
    (degreeAuxPaint P f ∩ degreeAuxPaint (E∪X) g).card≤2*(S.card-1) := by
  have hSub : degreeAuxPaint P f ∩ degreeAuxPaint (E∪X) g ⊆
      degreeAuxPaint (degreeAuxInducedEdges (E∪X) S) g := by
    intro z hz
    obtain ⟨hP,hF⟩ := mem_inter.mp hz
    obtain ⟨e,he,heq⟩ := mem_image.mp hP
    obtain ⟨e',he',heq'⟩ := mem_image.mp hF
    have hEq := finitePin_canonicalEdge_eq_roles (f e.1) (f e.2) (g e'.1) (g e'.2)
      (heq.trans heq'.symm)
    obtain ⟨hL,hR⟩ := hW e he
    have hBoth : g e'.1∈W ∧ g e'.2∈W := by
      rcases hEq with h|h
      · exact ⟨h.1 ▸ hL,h.2 ▸ hR⟩
      · exact ⟨h.2 ▸ hR,h.1 ▸ hL⟩
    exact mem_image.mpr ⟨e',mem_filter.mpr ⟨he',(hS e' he').1 hBoth.1,(hS e' he').2 hBoth.2⟩,heq'⟩
  exact (card_le_card hSub).trans ((card_image_le).trans
    (degree_aux_rooted_two_tree_extra_overlap E X S h0 hOrd hXOrd hPar hX))

theorem degree_aux_paint_card (E : Finset (ℕ×ℕ)) (f : ℕ→ℕ)
    (hf : Function.Injective f) (hOrd : ∀ e∈E,e.1<e.2) :
    (degreeAuxPaint E f).card=E.card := by
  unfold degreeAuxPaint
  apply card_image_of_injOn
  intro e he e' he' heq
  rcases finitePin_canonicalEdge_eq_roles _ _ _ _ heq with h|h
  · exact Prod.ext (hf h.1) (hf h.2)
  · have hL := hOrd e he
    have hR := hOrd e' he'
    have hl := hf h.1
    have hr := hf h.2
    omega
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

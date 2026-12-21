module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOtherSpoke
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeEarlierVertices (X : Finset Offer) (q : Offer) : Finset ℕ :=
  degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGatePriorBirths X q.c))

def OffNativeLiteralFirstRepeat (C : DegreeGateCoverChart) (X : Finset Offer) (q : Offer) : Prop :=
  q∈X ∧ Set.InjOn C.φ ↑(offNativeEarlierVertices X q) ∧
    C.φ q.c∈(offNativeEarlierVertices X q).image C.φ

theorem off_native_literal_first_repeat_unique
    (C : DegreeGateCoverChart) (X : Finset Offer) (hRoster : X⊆C.roster)
    (hAnc : DegreeGateAncestral X) (hUnique : degreeGateUniqueBirthTop C)
    (q t : Offer) (hq : OffNativeLiteralFirstRepeat C X q)
    (ht : OffNativeLiteralFirstRepeat C X t) : q=t := by
  have hEarlier (r w : Offer) (hr : OffNativeLiteralFirstRepeat C X r)
      (hw : OffNativeLiteralFirstRepeat C X w) (hLt : r.c<w.c) : False := by
    let Xr := degreeGatePriorBirths X r.c
    let Xw := degreeGatePriorBirths X w.c
    obtain ⟨x,hx,hEq⟩ := mem_image.mp hr.2.2
    have hX : Xr⊆Xw := by
      intro g hg
      obtain ⟨hgX,hgR⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨hgX,hgR.trans hLt⟩
    have hxW : x∈offNativeEarlierVertices X w := by
      obtain ⟨b,hb,hxB⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨b,degree_gate_support_mono _ _ hX hb,hxB⟩
    have hrW : r.c∈offNativeEarlierVertices X w := by
      unfold offNativeEarlierVertices
      rw [degree_gate_ancestral_vertices_eq _ (degree_gate_prior_ancestral X hAnc w.c)]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hr.1,hLt⟩)))
    have hStrict : x<r.c := by
      unfold offNativeEarlierVertices at hx
      rw [degree_gate_ancestral_vertices_eq _ (degree_gate_prior_ancestral X hAnc r.c)] at hx
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · have ha := r.ab; have hb := r.bc; omega
      · have ha := r.ab; have hb := r.bc; omega
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hp).2
    exact hStrict.ne (hw.2.1 hxW hrW hEq)
  rcases lt_trichotomy q.c t.c with h|h|h
  · exact False.elim (hEarlier q t hq ht h)
  · exact hUnique q (hRoster hq.1) t (hRoster ht.1) h
  · exact False.elim (hEarlier t q ht hq h)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffFreshFormalBirthProjectsLink
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Exhaustion step for the paid roster: the two formal paths
selected by actual raw addresses project to genuine host link
walks, and re-encoding their projected third labels recovers
exactly the original raw suffix, not just its endpoints. -/
theorem off_fresh_formal_path_exhausts_reverse_arm
    (S : DegreeGateCoverChart) (G : Graph) (T : Finset Offer)
    (hTyped : degreeGateTyped S T) (hLive : ∀ τ∈T,Eligible G τ)
    (complete : ∀ τ,Eligible G τ → τ∈T)
    (a : ℕ) (base : Offer) (L : List (Offer×Edge)) :
    ∀ (e : Edge) (x : ℕ),
      OffFreshFormalFocus S a x e → offFreshFormalBirthPath e L →
      (∀ q∈L,q.1∈S.roster) → (∀ q∈L,offFreshIncidentFormal a q.2) →
      let Y := L.map (fun q => S.φ q.1.c)
      (x::Y).IsChain (offFreshPhysicalLink G (S.φ a)) ∧
      offFreshPaintedFormalSteps S L=
        offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x Y := by
  induction L with
  | nil => intro e x _ _ _ _; simp [offFreshReverseWord,offFreshPaintedFormalSteps]
  | cons q L ih =>
    obtain ⟨t,g⟩ := q
    intro e x hF hPath hRoster hAnchor Y
    obtain ⟨hParent,hChild,hTail⟩ := hPath
    have ht := hRoster (t,g) List.mem_cons_self
    obtain ⟨b,hB,hPaintB⟩ := hF
    have hp : degreeGateBirthParent t=(a,b) ∨ degreeGateBirthParent t=(b,a) :=
      hParent.symm ▸ hB
    have hLink := off_fresh_formal_birth_projects_link S G T hTyped hLive t ht a b hp
    rw [hPaintB] at hLink
    have hOld : a=t.a ∨ a=t.b := by
      rcases hp with hp'|hp'
      · exact Or.inl (congrArg Prod.fst hp').symm
      · exact Or.inr (congrArg Prod.snd hp').symm
    have hNe : a≠t.c := by
      rcases hOld with h|h
      · rw [h]; exact ne_of_lt (t.ab.trans t.bc)
      · rw [h]; exact ne_of_lt t.bc
    have hG : g=(a,t.c) := by
      have hAt := hAnchor (t,g) List.mem_cons_self
      rcases hChild with rfl|rfl
      · have ha : a=t.a := hAt.resolve_right hNe
        rw [ha]
      · have ha : a=t.b := hAt.resolve_right hNe
        rw [ha]
    have hNext : OffFreshFormalFocus S a (S.φ t.c) g := ⟨t.c,Or.inl hG,rfl⟩
    obtain ⟨hChain,hRec⟩ := ih g (S.φ t.c) hNext hTail
      (fun q hq=>hRoster q (List.mem_cons_of_mem _ hq))
      (fun q hq=>hAnchor q (List.mem_cons_of_mem _ hq))
    let Rt := offFreshTotalFace (S.φ a) base x (S.φ t.c)
    have hCanon := off_fresh_total_face_of_link G (S.φ a) base x (S.φ t.c) hLink
    have hCanonLive := off_fresh_face_in_live_roster G T complete (S.φ a) x (S.φ t.c) hLink
    have hRt : canonicalEdge (S.φ a) x∈Rt.edges := by
      change canonicalEdge (S.φ a) x∈
        (offFreshTotalFace (S.φ a) base x (S.φ t.c)).edges
      rw [hCanon]
      exact hCanonLive.2.1
    have hRtThird : degreeGateThird (canonicalEdge (S.φ a) x) Rt=S.φ t.c := by
      change degreeGateThird (canonicalEdge (S.φ a) x)
        (offFreshTotalFace (S.φ a) base x (S.φ t.c))=S.φ t.c
      rw [hCanon]
      exact (off_fresh_face_exact (S.φ a) x (S.φ t.c)
        hLink.2.1.symm hLink.2.2.1.symm hLink.1).2.1
    have hParentPhysical := off_fresh_formal_focus_paint S a x e ⟨b,hB,hPaintB⟩
    have hParRaw : degreeGatePaintEdge S.φ (degreeGateBirthParent t)=canonicalEdge (S.φ a) x :=
      (congrArg (degreeGatePaintEdge S.φ) hParent).trans hParentPhysical
    have htRim : canonicalEdge (S.φ a) x∈(S.physical t).edges := by
      rw [←hParRaw]
      apply List.mem_toFinset.mp
      rw [←S.label t ht]
      exact Finset.mem_image_of_mem _ (by simp [Offer.edges,degreeGateBirthParent])
    have hThird := off_fresh_atlas_birth_top_readout S t ht
    rw [hParRaw] at hThird
    have hτ : S.physical t=Rt :=
      degree_gate_offer_third_injective _ _ _ htRim hRt (hThird.trans hRtThird.symm)
    constructor
    · exact List.isChain_cons_cons.mpr ⟨hLink,hChain⟩
    · change (S.physical t,degreeGatePaintEdge S.φ g)::offFreshPaintedFormalSteps S L =
        (Rt,canonicalEdge (S.φ a) (S.φ t.c))::
          offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) (S.φ t.c)
            (L.map (fun q=>S.φ q.1.c))
      rw [hτ,hG,hRec]
      rfl

#print axioms off_fresh_formal_path_exhausts_reverse_arm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

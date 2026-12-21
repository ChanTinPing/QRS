module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkLiveTriangle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Graft an arbitrary simple live link arm to the original
recursive word. Parent omission is checked at every step: the
new rim label is outside the previous face, not merely a
different oriented child. No new label is chosen by the graft. -/
theorem off_native_actual_clean_link_arm_graft
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x s : ℕ) (L : List ℕ) (p : Option Offer)
    (hDistinct : (s::L).Nodup) (hx : x∉s::L)
    (hRim : offShortAliasRimPathEdges (s::L)⊆G.toFinset)
    (hStars : (s::L).toFinset.image (edge x)⊆G.toFinset)
    (hParent : ∀ q,p=some q → ∀ y∈L,y∉faceVerts q) :
    ∃ W : DegreeGateWord,
      OffShortAliasRimTrace x s L W ∧
      degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) (edge x s) p W ∧
      W.length=L.length ∧
      (∀ z,(s::L).getLast?=some z→degreeGateWordEnd (edge x s) W=edge x z) ∧
      (∀ w∈W,∃ u v,edge u v∈offShortAliasRimPathEdges (s::L) ∧
        u≠x ∧ v≠x ∧ faceVerts w.1={x,u,v}) := by
  classical
  induction L generalizing s p with
  | nil =>
    exact ⟨[],trivial,trivial,rfl,by intro z hz; simp at hz; simp [hz,degreeGateWordEnd],by simp⟩
  | cons y L ih =>
    obtain ⟨hs,hYL⟩ := List.nodup_cons.mp hDistinct
    have hxs : x≠s := fun h=>hx (h ▸ List.mem_cons_self)
    have hxy : x≠y := fun h=>hx (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hsy : s≠y := fun h=>hs (h ▸ List.mem_cons_self)
    have h₁ : edge x s∈G.toFinset := hStars (mem_image_of_mem _ (List.mem_toFinset.mpr List.mem_cons_self))
    have h₂ : edge x y∈G.toFinset := hStars (mem_image_of_mem _ (List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h₃ : edge s y∈G.toFinset := hRim (mem_insert_self _ _)
    obtain ⟨q,⟨hq,hFace⟩,_⟩ := off_native_link_three_live_offer N G hG x s y hxs hxy hsy h₁ h₂ h₃
    have hTailRim : offShortAliasRimPathEdges (y::L)⊆G.toFinset :=
      fun e he=>hRim (mem_insert_of_mem he)
    have hTailStars : (y::L).toFinset.image (edge x)⊆G.toFinset := by
      intro e he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact hStars (mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp ht))))
    have hExc : ∀ r,(some q : Option Offer)=some r → ∀ z∈L,z∉faceVerts r := by
      intro r hr z hz
      have hQr : q=r := Option.some.inj hr
      subst r
      rw [hFace]
      simp only [mem_insert,mem_singleton]
      intro h
      rcases h with rfl|rfl|rfl
      · exact hx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
      · exact hs (List.mem_cons_of_mem _ hz)
      · exact (List.nodup_cons.mp hYL).1 hz
    obtain ⟨W,hTrace,hAllowed,hLen,hEnd,hEdges⟩ := ih y (some q) hYL
      (fun h=>hx (List.mem_cons_of_mem _ h)) hTailRim hTailStars hExc
    have hOmit : some q≠p := by
      intro hp
      have hBad := hParent q hp.symm y List.mem_cons_self
      rw [hFace] at hBad
      exact hBad (by simp)
    have hp₁ : edge x s∈q.edges := by
      apply mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hxs⟩) <;> rw [hFace] <;> simp
    have hp₂ : edge x y∈q.edges := by
      apply mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hxy⟩) <;> rw [hFace] <;> simp
    have hNe : edge x y≠edge x s := by intro h; rcases edge_eq_iff.mp h with h|h; exact hsy h.2.symm; exact hxs h.1
    refine ⟨(q,edge x y)::W,⟨hFace,rfl,hsy,hTrace⟩,⟨hq,hOmit,hp₁,hp₂,hNe,hAllowed⟩,
      by simp [hLen],?_,?_⟩
    · intro z hz
      have hZ : (y::L).getLast?=some z := by simpa using hz
      have hStep : degreeGateWordEnd (edge x s) ((q,edge x y)::W)=degreeGateWordEnd (edge x y) W := by
        simpa using degree_gate_word_end_append (edge x s) [(q,edge x y)] W
      exact hStep.trans (hEnd z hZ)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨s,y,mem_insert_self _ _,hxs.symm,hxy.symm,hFace⟩
      · obtain ⟨u,v,hu,hux,hvx,hf⟩ := hEdges w hw
        exact ⟨u,v,mem_insert_of_mem hu,hux,hvx,hf⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

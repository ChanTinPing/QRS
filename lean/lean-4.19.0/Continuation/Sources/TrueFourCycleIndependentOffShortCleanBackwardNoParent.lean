module

public import TrueFourCycleIndependentOffShortDecoratedRawInverse
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- If an entire old triangle is already enrolled, any later read of
that physical triangle is a genuine bad-label event. -/
theorem off_short_repeated_face_detected {G : Graph} {T : Finset Offer}
    (L : List (OffFreshBackwardMove G T)) :
    ∀ (s : OffFreshBackwardState G) (τ : CutFace T),
      faceVerts τ.val⊆s.2 → τ∈L.map Sigma.fst →
      (∀ i,¬offFreshActualBadLabelAt s L i) → False := by
  induction L with
  | nil => intro s τ _ h; simp at h
  | cons b L ih =>
    intro s τ hSub hMem hClean
    rcases List.mem_cons.mp hMem with he|he
    · subst τ
      -- Legality is not needed here: the third read always returns a vertex of its offer.
      have hz : degreeGateThird s.1.val b.1.val∈faceVerts b.1.val := by
        unfold degreeGateThird
        split_ifs <;> simp [faceVerts]
      exact hClean 0 (hSub hz)
    · apply ih (offFreshShortBackwardEnroll s b) τ _ he (fun i=>hClean (i+1))
      exact fun x hx=>Finset.mem_insert_of_mem (hSub hx)

/-- Reversal has no hidden parent exception. A clean backward word
has distinct physical faces and cannot revisit any fully enrolled
local face at the attachment. -/
theorem off_short_clean_backward_faces_nodup {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (L : List (OffFreshBackwardMove G T)) :
    ∀ s, s.1.val.1∈s.2 → s.1.val.2∈s.2 →
      (∀ e : CutEdge G,e.val.1≤e.val.2) →
      offFreshActualBackwardLegal hw s L →
      (∀ i,¬offFreshActualBadLabelAt s L i) →
      (L.map Sigma.fst).Nodup := by
  induction L with
  | nil => simp
  | cons b L ih =>
    intro s hx hy hSort hL hClean
    let t := offFreshShortBackwardEnroll s b
    let z := degreeGateThird s.1.val b.1.val
    have ht : t.2=insert z s.2 := rfl
    have hFace : faceVerts b.1.val={s.1.val.1,s.1.val.2,z} :=
      off_faceVerts_eq_endpoints_third _ _
        (mem_faceEdges.mp ((mem_physicalFace G T hw b.1 s.1).mp hL.1))
    have hSub : faceVerts b.1.val⊆t.2 := by
      rw [ht,hFace]
      intro x h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact Finset.mem_insert_of_mem hx
      · exact Finset.mem_insert_of_mem hy
      · exact Finset.mem_insert_self _ _
    have hEndpoints := off_fresh_short_backward_focus_stays_seen hw s b ⟨hx,hy⟩
      hL.1 hL.2.1 (hSort s.1)
    have hClean' : ∀ i,¬offFreshActualBadLabelAt t L i := fun i=>hClean (i+1)
    exact List.nodup_cons.mpr ⟨fun h=>off_short_repeated_face_detected L t b.1 hSub h hClean',
      ih t hEndpoints.1 hEndpoints.2 hSort hL.2.2.2 hClean'⟩

end
end JSP960.TrueFourCycle

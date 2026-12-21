module

public import TrueFourCycleIndependentOffShortGraftDeficit
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

theorem off_faceVerts_eq_endpoints_third (τ : Offer) (e : Edge) (h : e∈τ.edges) :
    faceVerts τ = {e.1,e.2,degreeGateThird e τ} := by
  have ha := τ.ab.ne
  have hb := τ.bc.ne
  have hc := (τ.ab.trans τ.bc).ne
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  all_goals
    simp [faceVerts,degreeGateThird,endpointOf,ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc]
  all_goals
    ext v
    simp [or_comm,or_left_comm,or_assoc]

def offBackwardFacesUnion {G : Graph} {T : Finset Offer} :
    List (OffFreshBackwardMove G T) → Finset ℕ
  | []=>∅
  | b::L=>faceVerts b.1.val ∪ offBackwardFacesUnion L

/-- The backward-read union is exactly local labels plus the vertices
of the true triangle occurrences. Both endpoints of the incoming
pivot are already in the local support. -/
theorem off_native_backward_true_face_footprint
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (hSort : ∀ e : CutEdge G,e.val.1≤e.val.2)
    (L : List (OffFreshBackwardMove G T)) :
    ∀ s, s.1.val.1∈s.2 → s.1.val.2∈s.2 →
      offFreshActualBackwardLegal hw s L →
      s.2 ∪ (offNativeBackwardNewLabels s L).toFinset =
        s.2 ∪ offBackwardFacesUnion L := by
  induction L with
  | nil => intro s _ _ _; simp [offNativeBackwardNewLabels,offBackwardFacesUnion]
  | cons b L ih =>
    intro s h₁ h₂ hLeg
    let t := offFreshShortBackwardEnroll s b
    let z := degreeGateThird s.1.val b.1.val
    have hT : t.2=insert z s.2 := rfl
    have hE := off_fresh_short_backward_focus_stays_seen hw s b ⟨h₁,h₂⟩
      hLeg.1 hLeg.2.1 (hSort s.1)
    have hI := ih t hE.1 hE.2 hLeg.2.2.2
    have hFace : faceVerts b.1.val={s.1.val.1,s.1.val.2,z} :=
      off_faceVerts_eq_endpoints_third _ _
        (mem_faceEdges.mp ((mem_physicalFace G T hw b.1 s.1).mp hLeg.1))
    have hLocal : s.2 ∪ faceVerts b.1.val=t.2 := by
      rw [hFace,hT]
      ext x
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (hx|rfl|rfl|rfl)
        · exact Or.inr hx
        · exact Or.inr h₁
        · exact Or.inr h₂
        · exact Or.inl rfl
      · rintro (rfl|hx)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl hx
    calc
      _ = t.2 ∪ (offNativeBackwardNewLabels t L).toFinset := by
        change (s.2 ∪ (z::offNativeBackwardNewLabels t L).toFinset)=_
        rw [List.toFinset_cons,hT]
        ext x
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
      _ = t.2 ∪ offBackwardFacesUnion L := hI
      _ = _ := by simp only [offBackwardFacesUnion,←Finset.union_assoc,hLocal]

end
end JSP960.TrueFourCycle

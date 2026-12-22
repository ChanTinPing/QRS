module

public import TrueFourCycleIndependentOffShortSoleAliasActualLocalAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offShortFormalOther (x : ℕ) (e : Edge) : ℕ :=
  if x=e.1 then e.2 else e.1

/-- A real birth at an anchor-preserving formal step reads as
the actual face of a physical link move. Physical edge and type
are preserved, including when the other endpoint is the sole alias. -/
theorem off_short_actual_atlas_step_rim
    (C : DegreeGateCoverChart) (t : Offer) (ht : t∈C.roster) (f : Edge)
    (hF : degreeGateBirthChild t f) (x : ℕ)
    (hIn : x∈({t.a,t.b}:Finset ℕ)) (hOut : x∈({f.1,f.2}:Finset ℕ)) :
    let s := C.φ (offShortFormalOther x (degreeGateBirthParent t))
    let y := C.φ (offShortFormalOther x f)
    faceVerts (C.physical t)={C.φ x,s,y} ∧
      degreeGatePaintEdge C.φ f=edge (C.φ x) y ∧ s≠y := by
  have hAB : edge (C.φ t.a) (C.φ t.b)∈faceEdges (C.physical t) := by
    rw [faceEdges,←C.label t ht]
    exact Finset.mem_image.mpr ⟨(t.a,t.b),List.mem_toFinset.mpr (by simp [Offer.edges]),rfl⟩
  have hAC : edge (C.φ t.a) (C.φ t.c)∈faceEdges (C.physical t) := by
    rw [faceEdges,←C.label t ht]
    exact Finset.mem_image.mpr ⟨(t.a,t.c),List.mem_toFinset.mpr (by simp [Offer.edges]),rfl⟩
  have hBC : edge (C.φ t.b) (C.φ t.c)∈faceEdges (C.physical t) := by
    rw [faceEdges,←C.label t ht]
    exact Finset.mem_image.mpr ⟨(t.b,t.c),List.mem_toFinset.mpr (by simp [Offer.edges]),rfl⟩
  obtain ⟨hA,hB,hAB⟩ := edge_mem_faceEdges_iff.mp hAB
  obtain ⟨_,hC,hAC⟩ := edge_mem_faceEdges_iff.mp hAC
  have hBC := (edge_mem_faceEdges_iff.mp hBC).2.2
  have hFace : faceVerts (C.physical t)={C.φ t.a,C.φ t.b,C.φ t.c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    · simp [faceVerts_card,hAB,hAC,hBC]
  rcases hF with rfl|rfl
  · have hx : x=t.a := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hIn hOut
      rcases hOut with h|h
      · exact h
      · rcases hIn with h'|h'
        · exact (t.ab.trans t.bc).ne (h'.symm.trans h) |>.elim
        · exact t.bc.ne (h'.symm.trans h) |>.elim
    subst x
    simp only [offShortFormalOther,degreeGateBirthParent,hFace]
    exact ⟨rfl,rfl,hBC⟩
  · have hx : x=t.b := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hIn hOut
      rcases hOut with h|h
      · exact h
      · rcases hIn with h'|h'
        · exact ((t.ab.trans t.bc).ne (h'.symm.trans h)).elim
        · exact (t.bc.ne (h'.symm.trans h)).elim
    subst x
    have hPrev : offShortFormalOther t.b (degreeGateBirthParent t) = t.a := by
      unfold offShortFormalOther
      exact ite_eq_right (show t.b ≠ (degreeGateBirthParent t).1 from t.ab.ne.symm)
    simp only [hFace,hPrev]
    simp only [offShortFormalOther,ite_true]
    exact ⟨Finset.insert_comm _ _ _,rfl,hAC⟩

/-- The two actual atlas suffixes can now be injected into literal
physical rim walks on their common anchor link. -/
theorem off_short_actual_atlas_arm_rim_readout
    (C : DegreeGateCoverChart) (e f : Edge) (W : List (Offer×Edge))
    (h : OffShortAtlasArm C e W f) (x : ℕ)
    (hX : x∈({e.1,e.2}:Finset ℕ))
    (hAll : ∀ z∈W,x∈({z.2.1,z.2.2}:Finset ℕ)) :
    let V := W.map (fun p=>C.φ (offShortFormalOther x p.2))
    OffShortAliasRimTrace (C.φ x) (C.φ (offShortFormalOther x e)) V
      (offShortAtlasPaintArm C W) := by
  induction h with
  | empty => trivial
  | step ht hf hTail ih =>
    have hOut := hAll _ List.mem_cons_self
    obtain ⟨hFace,hEdge,hNe⟩ := off_short_actual_atlas_step_rim C _ ht _ hf x hX hOut
    exact ⟨hFace,hEdge,hNe,ih hOut (fun z hz=>hAll z (List.mem_cons_of_mem _ hz))⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleHigherOffInvokedFacePalette
public import TrueFourCycleHigherOffSharedHomeCorner
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped Classical
noncomputable section

/-- Keep neutral seed chords in the physical set. Only its intersection
with the four rim anchors matters for root isolation. -/
def higherOffExceptionalPalette {m : ℕ} (L : BirthLog m) (extra : Edge) :
    Set Edge :=
  {p | ∃ U : Offer, L.asEnrollment.admitted U ∧
    ¬L.asEnrollment.birthFace U ∧ extra∈faceEdges U ∧
    ∃ f∈faceEdges U, higherOffBirthAnchor L f=p}

/-- At most one extra gives a single concrete exceptional palette.
No separate colour matching assumption remains for each actual face. -/
theorem higher_off_registered_face_palette {m : ℕ} (L : BirthLog m) (extra : Edge)
    (hExtra : L.extra⊆{extra}) (U : Offer)
    (hReg : faceEdges U⊆L.ordinary∪L.extra) (hEnabled : enabled L.seed U=true) :
    ∀ e∈faceEdges U,∀ f∈faceEdges U,
      higherPaletteStep (higherOffExceptionalPalette L extra)
        (higherOffBirthAnchor L e) (higherOffBirthAnchor L f) := by
  have hAd : L.asEnrollment.admitted U := ⟨hReg,hEnabled⟩
  intro e he f hf
  by_cases hBirth : L.asEnrollment.birthFace U
  · obtain ⟨p,hP⟩ := higher_off_birth_anchor_face L hBirth
    exact Or.inl ((hP e he).trans (hP f hf).symm)
  · obtain ⟨p,hp,hPE⟩ := exceptional_has_extra hAd hBirth
    have hpE : p=extra := Finset.mem_singleton.mp (hExtra hPE)
    have hE : extra∈faceEdges U := hpE ▸ hp
    exact Or.inr ⟨⟨U,hAd,hBirth,hE,e,he,rfl⟩,⟨U,hAd,hBirth,hE,f,hf,rfl⟩⟩

theorem higher_off_pooled_job_actual_root_palette {O C : Type*}
    {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {seen : Finset ℕ} {xs : List (Action C O)} (H : Chronology P seen xs)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) {seed : Finset Edge}
    (hSeed : seed⊆within seen g.toFinset)
    (hEnabled : ∀ U∈os,enabled seed U=true)
    (J : MixedJob O C ℝ) (k : ℕ)
    (hSub : ∀ a∈mixedJobTrace P k J,a∈xs)
    (extra : Edge) (rootColour : Edge) :
    let L := H.birthLog P hHost hCanon hSeed
    (L.extra⊆{extra}) →
    (∀ e∈(P.data J.root).focus,higherOffBirthAnchor L e=rootColour) →
    ∀ c o,Action.read c o∈mixedJobTrace P k J →
      ∀ e∈(P.data c).focus,
        higherPaletteStep (higherOffExceptionalPalette L extra) rootColour
          (higherOffBirthAnchor L e) := by
  intro L hExtra hRoot
  let B := higherOffExceptionalPalette L extra
  let OK := fun c => ∀ e∈(P.data c).focus,
    higherPaletteStep B rootColour (higherOffBirthAnchor L e)
  change ∀ c o,Action.read c o∈(timed J.get P.catalog P.next k J.root J.cutoff).1 → OK c
  apply higher_off_causal_palette_reads P.next OK
    (timed_causal J.get P.catalog P.next k J.root J.cutoff ({J.root},∅) (Set.mem_singleton _))
  · intro c hc
    have he : c=J.root := Set.mem_singleton_iff.mp hc
    subst c
    intro e he
    exact Or.inl (hRoot e he).symm
  · simp
  · intro c o hc hOk
    obtain ⟨ho,hReg⟩ := higher_off_actual_invoked_face_registered P H hHost hCanon hSeed
      (hSub _ hc)
    exact higher_off_invoked_face_palette_child P (higherOffBirthAnchor L) B rootColour ho hOk
      (higher_off_registered_face_palette L extra hExtra (P.kind o) hReg
        (hEnabled _ (P.sound c o ho).1))

#print axioms higher_off_pooled_job_actual_root_palette
#print axioms higher_off_registered_face_palette
end
end JSP960.TrueFourCycle

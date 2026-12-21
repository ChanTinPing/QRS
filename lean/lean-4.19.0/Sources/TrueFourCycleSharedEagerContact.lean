module

public import TrueFourCycleFirstExtraOffers
public import BookJointSurvivalOutsideOrientation
@[expose] public section

/-! A physical type read eagerly from two colours cannot be charged
as a new ordinary candidate. Once the two focus resources have been
registered, the whole triangle support is already registered. If
their ordinary seed colours differ, its enabled type forces an
actual extra edge before invoking either copy. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

theorem birth_face_is_monochrome {m : ℕ} (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) (d : SeedTag L.seed) {U : Offer}
    (hU : L.asEnrollment.birthFace U) :
    ∃ k : SeedTag L.seed, ∀ e ∈ faceEdges U,
      edgeColour (BirthLog.ordinaryOnly L hP) (ordinaryOnly_extra_empty L hP) d e = k := by
  let L₀ := BirthLog.ordinaryOnly L hP
  let h0 := ordinaryOnly_extra_empty L hP
  obtain ⟨i,hi⟩ := L.birthFace_index hU
  have hE := L.birthFace_edges i hi
  refine ⟨edgeColour L₀ h0 d (pivotResource L i),?_⟩
  intro e he
  have hSet : faceEdges U = {pivotResource L i,bornResource L i false,bornResource L i true} := hE
  rw [hSet] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · rfl
  · exact edgeColour_born_parent L₀ h0 d i false
  · exact edgeColour_born_parent L₀ h0 d i true

/-- Unequal ordinary seed colours rule out an ordinary physical birth
type. An enabled, registered shared read must expose a genuine extra,
even when its third label has not been used by a positive invocation. -/
theorem differently_coloured_focus_reads_force_extra {m : ℕ} (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) (d : SeedTag L.seed)
    {U : Offer} {e f : Edge} (he : e ∈ faceEdges U) (hf : f ∈ faceEdges U)
    (heO : e ∈ L.ordinary) (hfO : f ∈ L.ordinary)
    (hColour :
      edgeColour (BirthLog.ordinaryOnly L hP) (ordinaryOnly_extra_empty L hP) d e ≠
      edgeColour (BirthLog.ordinaryOnly L hP) (ordinaryOnly_extra_empty L hP) d f)
    (hU : faceEdges U ⊆ L.host) (hEnabled : enabled L.seed U = true) :
    ∃ q, q ∈ faceEdges U ∧ q ∈ L.extra := by
  have hNe : e ≠ f := by
    intro heq
    exact hColour (congrArg _ heq)
  have heIn := (Finset.mem_filter.mp (L.ordinaryWithin heO)).2
  have hfIn := (Finset.mem_filter.mp (L.ordinaryWithin hfO)).2
  have hSeen : faceVerts U ⊆ L.enrolled :=
    two_focus_resources_enroll_face he hf hNe heIn.1 heIn.2 hfIn.1 hfIn.2
  have hReg := L.known_face_registered U hU hSeen
  have hNoBirth : ¬L.asEnrollment.birthFace U := by
    intro hBirth
    obtain ⟨k,hCol⟩ := birth_face_is_monochrome L hP d hBirth
    exact hColour ((hCol e he).trans (hCol f hf).symm)
  have hAd : L.asEnrollment.admitted U := ⟨hReg,hEnabled⟩
  exact exceptional_has_extra hAd hNoBirth

/-- In the sector with a single registered extra, the third edge of
such a cross-colour read is that very extra. No extra clock or extra
embedding can be charged for a second copy at the same face. -/
theorem differently_coloured_focus_reads_use_unique_extra {m : ℕ} (L : BirthLog m)
    (hP : ∀ i, pivotResource L i ∈ L.ordinary) (d : SeedTag L.seed)
    {U : Offer} {e f q : Edge} (he : e ∈ faceEdges U) (hf : f ∈ faceEdges U)
    (heO : e ∈ L.ordinary) (hfO : f ∈ L.ordinary)
    (hColour :
      edgeColour (BirthLog.ordinaryOnly L hP) (ordinaryOnly_extra_empty L hP) d e ≠
      edgeColour (BirthLog.ordinaryOnly L hP) (ordinaryOnly_extra_empty L hP) d f)
    (hU : faceEdges U ⊆ L.host) (hEnabled : enabled L.seed U = true)
    (hUnique : L.extra = {q}) : q ∈ faceEdges U := by
  obtain ⟨z,hz,hz'⟩ := differently_coloured_focus_reads_force_extra L hP d he hf heO hfO
    hColour hU hEnabled
  rw [hUnique,Finset.mem_singleton] at hz'
  exact hz' ▸ hz

end
end JSP960.TrueFourCycle

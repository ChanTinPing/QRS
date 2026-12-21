module

public import TrueFourCycleForwardAssayPrune
public import BookJointSurvivalBirthOwnership
@[expose] public section

/-! Future positive forward marks cannot be claimed as births by older
backward probes. If their third label is already enrolled nevertheless,
their whole physical triangle is registered and a genuine extra edge of
that triangle is already present in the completed prefix. The clock
comparison here is in the accepting worlds, and excludes the switched
type unless its two values are separately checked. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem earlier_forward_blocks_no_invocation_of_future_type
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (pivot : Offer) (time : ℝ)
    (hBefore : ∀ J∈jobs,J.get J.offer < time)
    (hSameLater : ∀ J∈jobs,∀ o,P.kind o=pivot → time≤J.get o) :
    ∀ c o, Action.invoke c o∈forwardPaidCompilation P k jobs → P.kind o≠pivot := by
  intro c o ho hEq
  have hh := List.mem_flatMap.mp ho
  obtain ⟨J,hJ,hM⟩ := hh
  have hLater := hSameLater J hJ o hEq
  simp only [forwardPaidBlock,List.mem_cons] at hM
  rcases hM with hM|hM|hM
  · cases hM
  · cases hM
    exact (not_lt_of_ge hLater) (hBefore J hJ)
  · have hEarlier := timed_invocation_below_top J.get P.catalog P.next k (P.next J.offer)
      (J.get J.offer) hM
    exact (not_lt_of_ge hLater) (hEarlier.trans (hBefore J hJ))

set_option maxHeartbeats 750000 in
theorem already_opened_forward_label_forces_actual_extra
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (c : C) (o : O) (t : ℝ) (seen : Finset ℕ) (seed : Finset Edge)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : seed⊆within seen g.toFinset)
    (hStart : ForwardJobsReady P seen jobs)
    (hBefore : ∀ J∈jobs,J.get J.offer < t)
    (hSameLater : ∀ J∈jobs,∀ p,P.kind p=P.kind o → t≤J.get p)
    (hCat : o∈P.catalog c)
    (hFocus : coversFocus (advance P seen (forwardPaidCompilation P k jobs)) (P.data c).focus)
    (hEnabled : enabled seed (P.kind o)=true)
    (hSeen : (visit P c o).third∈advance P seen (forwardPaidCompilation P k jobs)) :
    ∃ e ∈ faceEdges (P.kind o), e∈extraSnapshot P seed seen (forwardPaidCompilation P k jobs) := by
  let early := forwardPaidCompilation P k jobs
  let h := forward_paid_compilation_chronology P k seen jobs hStart
  let L := h.birthLog P hHost hCanon hSeed
  have hEn : L.enrolled = advance P seen early := h.birthLog_enrolled P hHost hCanon hSeed
  have hB := visit_spec P hCat
  have hAB := hFocus _ hB.2
  have hAll : faceVerts (P.kind o)⊆L.enrolled := by
    rw [hEn,←hB.1,(visit P c o).verts]
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact hSeen
    · exact hAB.1
    · exact hAB.2
  have hNo : ¬L.asEnrollment.birthFace (P.kind o) := by
    intro hb
    obtain ⟨a,p,hP,hEq⟩ := h.birthFace_was_invoked P hHost hCanon hSeed hb
    exact earlier_forward_blocks_no_invocation_of_future_type P k jobs (P.kind o) t
      hBefore hSameLater a p hP hEq
  obtain ⟨e,he,hX⟩ := exceptional_has_extra
    ⟨L.known_face_registered _ (hHost _ (P.sound _ _ hCat).1) hAll,hEnabled⟩ hNo
  exact ⟨e,he,(h.extraSnapshot_eq P hHost hCanon hSeed) ▸ hX⟩

end
end JSP960.TrueFourCycle


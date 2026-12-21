module

public import BookJointSurvivalTimelineSafety
@[expose] public section

/-! Coherence between an interleaved timeline prefix and its reconstructed
birth geometry. Repeated reads register an actual extra, unless they
are a birth face or are already ruled out by seed disabling. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

theorem firstIntroductions_seenAfter {seen : Finset ℕ} (vs : List PivotVisit) :
    seenAfter seen (firstIntroductions seen vs) = seenAfter seen vs := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v.third ∈ seen
    · rw [firstIntroductions,ite_eq_left hv,seenAfter_cons,Finset.insert_eq_of_mem hv,ih]
    · rw [firstIntroductions,ite_eq_right hv,seenAfter_cons,seenAfter_cons,ih]

theorem IntroductionTrace.enrolled_eq_seenAfter {host seed : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs)
    (hCanon : ∀ e ∈ host, e.1 < e.2) (hSeed : seed ⊆ within seen host) :
    (h.toBirthLog hCanon hSeed).enrolled = seenAfter seen vs := by
  ext x
  simp only [BirthLog.enrolled,IntroductionTrace.toBirthLog,seenAfter,Finset.mem_union,
    Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset,List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨vs.get i,List.get_mem _ _,hi⟩
  · rintro ⟨v,hv,hvX⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
    change vs.get ⟨i,hi⟩ = v at he
    exact ⟨⟨i,hi⟩,by rw [he,hvX]⟩

namespace Timeline
open JSP960.BookSingleSurvival.Actual PhysicalInvocation
variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

noncomputable def Chronology.birthLog
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset) :=
  (Chronology.invoked_legal P hHost h).birthLog hCanon hSeed

theorem Chronology.birthLog_enrolled
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset) :
    (h.birthLog P hHost hCanon hSeed).enrolled = advance P seen xs := by
  rw [Chronology.birthLog,VisitTrace.birthLog,IntroductionTrace.enrolled_eq_seenAfter,
    firstIntroductions_seenAfter,advance_eq_seenAfter]

/-- Exact extraction for the repeated-read case of the collision
detector. The extra is an actual edge of the prefix snapshot; no later
invocation, final graph, or invented closing edge is needed. If a type is
a birth face its distinguished parent exception must instead be used. -/
theorem repeated_read_registered_extra (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {early middle late : List (Action C O)}
    {c d : C} {o p : O} {e f : Edge}
    (h : Chronology P seen ((early++Action.read c o::middle)++Action.read d p::late))
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hKind : P.kind o = P.kind p)
    (he : e ∈ (P.data c).focus) (heF : e ∈ faceEdges (P.kind o))
    (hf : f ∈ (P.data d).focus) (hfF : f ∈ faceEdges (P.kind p))
    (hne : e ≠ f)
    (hEnable : enabled seed (P.kind p) = true) :
    let log := (h.prefix P).birthLog P hHost hCanon hSeed
    log.asEnrollment.birthFace (P.kind p) ∨
      ∃ er ∈ faceEdges (P.kind p), er ∈ log.extra := by
  intro L
  by_cases hBirth : L.asEnrollment.birthFace (P.kind p)
  · exact Or.inl hBirth
  · apply Or.inr
    have hm : p ∈ P.catalog d := (h.at_read P).1
    have hTriangle := hHost _ (P.sound _ _ hm).1
    have hu : Chronology P seen (early++Action.read c o::(middle++Action.read d p::late)) := by
      simpa only [List.append_assoc,List.cons_append] using h
    have hEn := two_reads_already_enrolled P hu hKind he heF hf hfF hne
    have hlog : L.enrolled = advance P seen (early++Action.read c o::middle) :=
      (h.prefix P).birthLog_enrolled P hHost hCanon hSeed
    rw [← hlog] at hEn
    exact exceptional_has_extra ⟨L.known_face_registered _ hTriangle hEn,hEnable⟩ hBirth

end Timeline
end JSP960.BookJointSurvival

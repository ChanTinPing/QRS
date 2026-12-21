module

public import BookJointSurvivalPrefixCharges
@[expose] public section

/-! A live extra is permanent. Read events cannot create a live extra;
new ordinary resources always touch the newly invoked label. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

theorem firstIntroductions_append (seen : Finset ℕ) (xs ys : List PivotVisit) :
    firstIntroductions seen (xs++ys) =
      firstIntroductions seen xs ++ firstIntroductions (seenAfter seen xs) ys := by
  induction xs generalizing seen with
  | nil => simp [firstIntroductions]
  | cons x xs ih =>
    by_cases h : x.third ∈ seen <;>
      simp only [List.cons_append,firstIntroductions,seenAfter_cons,h,ite_true,ite_false,ih]

theorem VisitTrace.suffix {host : Finset Edge} {seen : Finset ℕ} {xs ys : List PivotVisit}
    (h : VisitTrace host seen (xs++ys)) : VisitTrace host (seenAfter seen xs) ys := by
  induction xs generalizing seen with
  | nil => simpa using h
  | cons a xs ih =>
    cases h with
    | cons _ _ ht =>
      rw [seenAfter_cons]
      exact ih ht

theorem IntroductionTrace.mem_birthResources_iff {host seed : Finset Edge} {seen : Finset ℕ}
    {vs : List PivotVisit} (h : IntroductionTrace host seen vs)
    (hCanon : ∀ e ∈ host, e.1 < e.2) (hSeed : seed ⊆ within seen host) (e : Edge) :
    e ∈ birthResources (h.toBirthLog hCanon hSeed).label (h.toBirthLog hCanon hSeed).parent ↔
      ∃ v ∈ vs, ∃ b, edge v.third (v.pivot b) = e := by
  simp only [birthResources,Finset.mem_image,Finset.mem_univ,true_and,
    IntroductionTrace.toBirthLog]
  constructor
  · rintro ⟨⟨i,b⟩,he⟩
    exact ⟨vs.get i,List.get_mem _ _,b,he⟩
  · rintro ⟨v,hv,b,he⟩
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hv
    change vs.get ⟨i,hi⟩ = v at heq
    refine ⟨(⟨i,hi⟩,b),?_⟩
    change edge (vs.get ⟨i,hi⟩).third ((vs.get ⟨i,hi⟩).pivot b) = e
    rw [heq,he]

private theorem edge_both_known {e : Edge} {s : Finset ℕ} {u v : ℕ} (h : edge u v = e)
    (he : e.1 ∈ s ∧ e.2 ∈ s) : u ∈ s ∧ v ∈ s := by
  subst e
  rcases le_total u v with h | h
  · rwa [edge_of_le h] at he
  · rw [edge_comm,edge_of_le h] at he
    exact he.symm

/-- When later queries are added, a formerly extra edge never becomes an
ordinary birth resource. This is about the actual static host induced
on the ever-growing enrollment, not graph edges accepted chronologically. -/
theorem VisitTrace.extra_monotone_append {host seed : Finset Edge} {seen : Finset ℕ}
    {xs ys : List PivotVisit}
    (hOld : VisitTrace host seen xs) (hFull : VisitTrace host seen (xs++ys))
    (hCanon : ∀ e ∈ host, e.1 < e.2) (hSeed : seed ⊆ within seen host) :
    (hOld.birthLog hCanon hSeed).extra ⊆ (hFull.birthLog hCanon hSeed).extra := by
  intro e he
  let O := hOld.birthLog hCanon hSeed
  let F := hFull.birthLog hCanon hSeed
  have hO : O.enrolled = seenAfter seen xs := by
    dsimp [O,VisitTrace.birthLog]
    rw [IntroductionTrace.enrolled_eq_seenAfter,firstIntroductions_seenAfter]
  have hF : F.enrolled = seenAfter seen (xs++ys) := by
    dsimp [F,VisitTrace.birthLog]
    rw [IntroductionTrace.enrolled_eq_seenAfter,firstIntroductions_seenAfter]
  have hEn : O.enrolled ⊆ F.enrolled := by
    rw [hO,hF,seenAfter_append]
    exact seenAfter_extends _ _
  obtain ⟨hUE,hNot⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hH,h1,h2⟩ := Finset.mem_filter.mp hUE
  change e ∈ F.extra
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hH,hEn h1,hEn h2⟩,?_⟩
  intro hIn
  rcases Finset.mem_union.mp hIn with hs | hN
  · exact hNot (Finset.mem_union_left _ hs)
  · have hMem := (IntroductionTrace.mem_birthResources_iff hFull.first_legal hCanon hSeed _).mp hN
    obtain ⟨v,hv,b,hvE⟩ := hMem
    rw [firstIntroductions_append] at hv
    rcases List.mem_append.mp hv with hv | hv
    · have hB := (IntroductionTrace.mem_birthResources_iff hOld.first_legal hCanon hSeed _).mpr
        ⟨v,hv,b,hvE⟩
      exact hNot (Finset.mem_union_right _ hB)
    · have hvKnown : v.third ∈ seenAfter seen xs :=
        hO ▸ (edge_both_known hvE ⟨h1,h2⟩).1
      let ht := hFull.suffix.first_legal
      let M := ht.toBirthLog hCanon (Finset.empty_subset (within (seenAfter seen xs) host))
      obtain ⟨j,hj,hAt⟩ := List.mem_iff_getElem.mp hv
      have hIs : M.label ⟨j,hj⟩ = v.third := congrArg PivotVisit.third hAt
      exact (Nat.ne_of_gt (M.freshRank ⟨j,hj⟩)) (hIs ▸ M.initRank v.third hvKnown)

def listedBirthEdges (xs : List PivotVisit) : Finset Edge :=
  (xs.flatMap fun v => [edge v.third (v.pivot false),edge v.third (v.pivot true)]).toFinset

theorem mem_listedBirthEdges {xs : List PivotVisit} {e : Edge} :
    e ∈ listedBirthEdges xs ↔ ∃ v ∈ xs, ∃ b, edge v.third (v.pivot b) = e := by
  simp only [listedBirthEdges,List.mem_toFinset,List.mem_flatMap]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  constructor
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (hh | hh)
    · exact ⟨false,hh.symm⟩
    · exact ⟨true,hh.symm⟩
  · rintro ⟨b,hh⟩
    cases b <;> simp [hh]

theorem VisitTrace.extra_explicit {host seed : Finset Edge} {seen : Finset ℕ}
    {xs : List PivotVisit} (h : VisitTrace host seen xs)
    (hCanon : ∀ e ∈ host, e.1 < e.2) (hSeed : seed ⊆ within seen host) :
    (h.birthLog hCanon hSeed).extra =
      within (seenAfter seen xs) host \ (seed ∪ listedBirthEdges (firstIntroductions seen xs)) := by
  have hL :
      (h.birthLog hCanon hSeed).enrolled = seenAfter seen xs := by
    rw [VisitTrace.birthLog,IntroductionTrace.enrolled_eq_seenAfter,firstIntroductions_seenAfter]
  have hB : birthResources (h.birthLog hCanon hSeed).label (h.birthLog hCanon hSeed).parent =
      listedBirthEdges (firstIntroductions seen xs) := by
    ext e
    rw [mem_listedBirthEdges]
    exact IntroductionTrace.mem_birthResources_iff h.first_legal hCanon hSeed e
  unfold BirthLog.extra BirthLog.ordinary
  rw [hL,hB]
  rfl

namespace Timeline
open JSP960.BookSingleSurvival.Actual PhysicalInvocation
variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem Chronology.extra_monotone_append (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs ys : List (Action C O)}
    (h : Chronology P seen (xs++ys))
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset) :
    ((h.prefix P).birthLog P hHost hCanon hSeed).extra ⊆
      (h.birthLog P hHost hCanon hSeed).extra := by
  let hOld := (h.prefix P).invoked_legal P hHost
  have hAll := h.invoked_legal P hHost
  simp only [invocations_append,List.map_append] at hAll
  have hm := hOld.extra_monotone_append hAll hCanon hSeed
  rw [VisitTrace.extra_explicit _ hCanon hSeed,VisitTrace.extra_explicit _ hCanon hSeed] at hm
  unfold Chronology.birthLog
  rw [VisitTrace.extra_explicit _ hCanon hSeed,VisitTrace.extra_explicit _ hCanon hSeed]
  simpa only [invocations_append,List.map_append] using hm

end Timeline
end JSP960.BookJointSurvival

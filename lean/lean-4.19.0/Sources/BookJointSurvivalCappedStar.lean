module

public import BookJointSurvivalMixedAnneal
@[expose] public section

/-! The exact first-crossing cap. Extra edges omitted at the crossing
all touch the one fresh endpoint. No prior evaluated triangle touches it,
so full deletion of its incident offers is safe for prior cutoff assays. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open PhysicalInvocation
open scoped List

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem fresh_star_extra {seed : Finset Edge} {seen : Finset ℕ}
    {xs : List (Action C O)} {c : C} {o : O}
    (_hz : (visit P c o).third ∉ advance P seen xs) :
    ∀ e ∈ extraSnapshot P seed seen (xs++[Action.invoke c o]) \ extraSnapshot P seed seen xs,
      e.1 = (visit P c o).third ∨ e.2 = (visit P c o).third := by
  classical
  intro e he
  obtain ⟨hNew,hOld⟩ := Finset.mem_sdiff.mp he
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨hBase,hNeg⟩ := Finset.mem_sdiff.mp hNew
  obtain ⟨hIn,h₁,h₂⟩ := Finset.mem_filter.mp hBase
  have ha : advance P seen (xs++[Action.invoke c o]) =
      insert (visit P c o).third (advance P seen xs) := by simp
  have hBm {e' : Edge} (hx : e' ∈ (seed ∪ listedBirthEdges (firstIntroductions seen (timelineVisits P xs)))) :
      e' ∈ seed ∪ listedBirthEdges (firstIntroductions seen (timelineVisits P (xs++[Action.invoke c o]))) := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨v,hv,b,heq⟩ := mem_listedBirthEdges.mp h
      apply Finset.mem_union_right
      apply mem_listedBirthEdges.mpr
      refine ⟨v,?_ ,b,heq⟩
      rw [timelineVisits_append,firstIntroductions_append]
      exact List.mem_append_left _ hv
  apply hOld
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hIn,?_ ,?_⟩,fun h => hNeg (hBm h)⟩
  · rw [ha] at h₁
    exact (Finset.mem_insert.mp h₁).resolve_left hn.1
  · rw [ha] at h₂
    exact (Finset.mem_insert.mp h₂).resolve_left hn.2

theorem untouched_before_introduction
    {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    {z : ℕ} (hz : z ∉ advance P seen xs) :
    ∀ d t, Action.invoke d t ∈ xs → z ∉ faceVerts (P.kind t) := by
  intro d t hI hv
  exact hz ((h.invoked_face_known P hI).2 hv)

theorem crossing_prefix_and_capped_edges
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (h : Chronology P seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (q : ℕ) (hStart : (extraSnapshot P seed seen []).card < q)
    (hFull : q ≤ (extraSnapshot P seed seen xs).card) :
    ∃ (early late : List (Action C O)) (c : C) (o : O) (K : Finset Edge),
      xs = early ++ Action.invoke c o :: late ∧
      (visit P c o).third ∉ advance P seen early ∧
      (extraSnapshot P seed seen early).card < q ∧
      extraSnapshot P seed seen early ⊆ K ∧
      K ⊆ extraSnapshot P seed seen (early++[Action.invoke c o]) ∧ K.card = q ∧
      (∀ f ∈ K \ extraSnapshot P seed seen early, f.1 = (visit P c o).third ∨
        f.2 = (visit P c o).third) ∧
      (∀ d t, Action.invoke d t ∈ early → (visit P c o).third ∉ faceVerts (P.kind t)) := by
  obtain ⟨i,c,o,hi,hTake,hNew,hPrev,hCross⟩ := first_crossing_is_fresh P q hStart hFull
  let early := xs.take i
  let next := early++[Action.invoke c o]
  have hNext : next <+: xs := by
    change (xs.take i ++ [Action.invoke c o]) <+: xs
    rw [← hTake]
    exact List.take_prefix _ _
  have hOld : early <+: xs := List.take_prefix _ _
  obtain ⟨tail,ht⟩ := hNext
  have ht' : xs = early ++ (Action.invoke c o :: tail) := by simpa [next,List.append_assoc] using ht.symm
  have hC : Chronology P seen next := by
    have hx : Chronology P seen (next++tail) := ht.symm ▸ h
    exact hx.prefix P
  have hOldLe : (extraSnapshot P seed seen early).card ≤ q := (hPrev i le_rfl).le
  have hAfter : q ≤ (extraSnapshot P seed seen next).card := by
    change q ≤ (extraSnapshot P seed seen (xs.take i ++ [Action.invoke c o])).card
    rwa [← hTake]
  have hMon : extraSnapshot P seed seen early ⊆ extraSnapshot P seed seen next :=
    extraSnapshot_monotone_append P hHost hC hCanon hSeed
  obtain ⟨K,h₁,h₂,h₃⟩ := keep_exactly_at_crossing q hMon hOldLe hAfter
  refine ⟨early,tail,c,o,K,ht',hNew,hPrev i le_rfl,h₁,h₂,h₃,?_ ,?_⟩
  · intro f hf
    obtain ⟨hfK,hNot⟩ := Finset.mem_sdiff.mp hf
    exact fresh_star_extra P hNew f (Finset.mem_sdiff.mpr ⟨h₂ hfK,hNot⟩)
  · obtain ⟨u,hu⟩ := hOld
    exact untouched_before_introduction P (Chronology.prefix P (hu.symm ▸ h)) hNew

end JSP960.BookJointSurvival.Timeline

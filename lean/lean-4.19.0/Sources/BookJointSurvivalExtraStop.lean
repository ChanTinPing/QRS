module

public import BookJointSurvivalExtraMonotone
@[expose] public section

/-! The first crossing of the extra-resource budget is an actual fresh
invocation, or already holds at the root snapshot. All charges before the
crossing can be retained, and only enough of the final extras selected. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

noncomputable def timelineVisits (xs : List (Action C O)) : List PivotVisit :=
  (invocations xs).map fun p => visit P p.1 p.2

@[simp] theorem timelineVisits_append (xs ys : List (Action C O)) :
    timelineVisits P (xs ++ ys) = timelineVisits P xs ++ timelineVisits P ys := by
  simp [timelineVisits]

noncomputable def extraSnapshot (seed : Finset Edge) (seen : Finset ℕ) (xs : List (Action C O)) :
    Finset Edge :=
  within (advance P seen xs) g.toFinset \
    (seed ∪ listedBirthEdges (firstIntroductions seen (timelineVisits P xs)))

theorem Chronology.extraSnapshot_eq (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (h : Chronology P seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset) :
    extraSnapshot P seed seen xs = (h.birthLog P hHost hCanon hSeed).extra := by
  simp [Chronology.birthLog,VisitTrace.extra_explicit,extraSnapshot,advance_eq_seenAfter,timelineVisits]

theorem extraSnapshot_read (seed : Finset Edge) (seen : Finset ℕ)
    (xs : List (Action C O)) (c : C) (o : O) :
    extraSnapshot P seed seen (xs++[Action.read c o]) = extraSnapshot P seed seen xs := by
  simp [extraSnapshot,timelineVisits,invocations]

theorem extraSnapshot_old_invoke (seed : Finset Edge) (seen : Finset ℕ)
    (xs : List (Action C O)) (c : C) (o : O)
    (hOld : (visit P c o).third ∈ advance P seen xs) :
    extraSnapshot P seed seen (xs++[Action.invoke c o]) = extraSnapshot P seed seen xs := by
  have hOld' : (visit P c o).third ∈ seenAfter seen (timelineVisits P xs) := by
    rwa [advance_eq_seenAfter] at hOld
  simp only [extraSnapshot,advance_append,advance_cons,advance_nil,stepSeen_invoke,
    Finset.insert_eq_of_mem hOld,timelineVisits_append]
  have hl : timelineVisits P [Action.invoke c o] = [visit P c o] := rfl
  rw [hl,firstIntroductions_append,firstIntroductions,ite_eq_left hOld',firstIntroductions,List.append_nil]

theorem extraSnapshot_monotone_append
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs ys : List (Action C O)}
    (h : Chronology P seen (xs++ys))
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset) :
    extraSnapshot P seed seen xs ⊆ extraSnapshot P seed seen (xs++ys) := by
  rw [(h.prefix P).extraSnapshot_eq P hHost hCanon hSeed,h.extraSnapshot_eq P hHost hCanon hSeed]
  exact h.extra_monotone_append P hHost hCanon hSeed

/-- The prefix at the first positive crossing differs by one genuine
fresh invocation. In particular an eager list of arbitrarily many raw
reads cannot jump this budget. -/
theorem first_crossing_is_fresh {seed : Finset Edge} {seen : Finset ℕ}
    {xs : List (Action C O)} (q : ℕ)
    (hStart : (extraSnapshot P seed seen []).card < q)
    (hFull : q ≤ (extraSnapshot P seed seen xs).card) :
    ∃ (i : ℕ) (c : C) (o : O),
      i < xs.length ∧
      xs.take (i+1) = xs.take i ++ [Action.invoke c o] ∧
      (visit P c o).third ∉ advance P seen (xs.take i) ∧
      (∀ j ≤ i, (extraSnapshot P seed seen (xs.take j)).card < q) ∧
      q ≤ (extraSnapshot P seed seen (xs.take (i+1))).card := by
  classical
  let pred := fun j => q ≤ (extraSnapshot P seed seen (xs.take j)).card
  have hFind : ∃ j, pred j := ⟨xs.length,by simpa [pred] using hFull⟩
  let j := Nat.find hFind
  have hj : pred j := Nat.find_spec hFind
  have hj_le : j ≤ xs.length := Nat.find_min' hFind (by simpa [pred] using hFull)
  have hj_pos : 0 < j := by
    by_contra hn
    have he : j = 0 := by omega
    exact (Nat.not_le_of_gt hStart) (by simpa [pred,he] using hj)
  let i := j-1
  have hi : i < xs.length := by omega
  have hji : i+1 = j := by omega
  have hbefore : ∀ k ≤ i, (extraSnapshot P seed seen (xs.take k)).card < q := by
    intro k hk
    have hlt : k < Nat.find hFind := by change k < j; omega
    exact Nat.lt_of_not_ge (Nat.find_min hFind hlt)
  have hafter : q ≤ (extraSnapshot P seed seen (xs.take (i+1))).card := by
    simpa [pred,hji] using hj
  have he := List.take_succ_eq_append_getElem hi
  cases ha : xs[i] with
  | read c o =>
    rw [ha] at he
    rw [he,extraSnapshot_read] at hafter
    exact (Nat.not_le_of_gt (hbefore i le_rfl) hafter).elim
  | invoke c o =>
    rw [ha] at he
    refine ⟨i,c,o,hi,he,?_,hbefore,hafter⟩
    intro hOld
    rw [he,extraSnapshot_old_invoke P _ _ _ _ _ hOld] at hafter
    exact Nat.not_le_of_gt (hbefore i le_rfl) hafter

/-- The cut uses exactly q charges, never charging all at an overshoot;
all already registered pre-overshoot extra resources are retained. -/
theorem keep_exactly_at_crossing {old fresh : Finset Edge} (q : ℕ)
    (hsub : old ⊆ fresh) (hOld : old.card ≤ q) (hQ : q ≤ fresh.card) :
    ∃ keep, old ⊆ keep ∧ keep ⊆ fresh ∧ keep.card = q := by
  have hh : q-old.card ≤ (fresh \ old).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨added,ha,hn⟩ := Finset.exists_subset_card_eq hh
  refine ⟨old ∪ added,Finset.subset_union_left,Finset.union_subset hsub
    (ha.trans Finset.sdiff_subset),?_⟩
  have hDisj : Disjoint old added := Finset.disjoint_sdiff.mono_right ha
  rw [Finset.card_union_of_disjoint hDisj,hn]
  omega

end JSP960.BookJointSurvival.Timeline

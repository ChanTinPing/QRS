module

public import BookJointSurvivalMeasurable
@[expose] public section

/-!
Preceding-failure checks are actual completed checks. A candidate in the
eager list is not thereby an invocation. 
-/

namespace JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager

variable {O V : Type*} [LinearOrder V]

/-- The index-th candidate is actually called, as opposed to just being
read in the eager batch. The list is the chosen chronological order. -/
def invokedAt (get : O → V) (call : O → V → Program O V Bool) (threshold : V) :
    List (O × V) → ℕ → Prop
  | [], _ => False
  | (_,v) :: _, 0 => v < threshold
  | (o,v) :: os, k+1 =>
    (v < threshold → ((call o v).run get).2 = false) ∧
      invokedAt get call threshold os k

/-- Any retained actual child call certifies the completed failure of every
earlier eligible child. There's no rule forcing an eager later slot to
have been invoked. -/
theorem invokedAt_append_iff (get : O → V) (call : O → V → Program O V Bool)
    (threshold : V) (early late : List (O × V)) (o : O) (v : V) :
    invokedAt get call threshold (early ++ (o,v) :: late) early.length ↔
      v < threshold ∧
        ∀ p ∈ early, p.2 < threshold → ((call p.1 p.2).run get).2 = false := by
  induction early with
  | nil => simp [invokedAt]
  | cons p ps ih =>
    obtain ⟨j,w⟩ := p
    simp only [List.cons_append,List.length_cons,invokedAt,ih,List.forall_mem_cons]
    tauto

/-- In an actual admissible invocation, the cut scanner can keep the true
preceding checks and then continue on the selected suffix. Raw trace
concatenation is exact, including the empty or skipped prefix. -/
theorem tryChronological_append_of_preceding (get : O → V)
    (call : O → V → Program O V Bool) (threshold : V)
    (early late : List (O × V))
    (h : ∀ p ∈ early, p.2 < threshold → ((call p.1 p.2).run get).2 = false) :
    (tryChronological call threshold (early++late)).run get =
      (((tryChronological call threshold early).run get).1 ++
        ((tryChronological call threshold late).run get).1,
       ((tryChronological call threshold late).run get).2) := by
  induction early with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨o,v⟩ := p
    have ht : ∀ p ∈ ps, p.2 < threshold → ((call p.1 p.2).run get).2 = false :=
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    by_cases hv : v < threshold
    · have hFail := h (o,v) (by simp) hv
      simp only [tryChronological,List.cons_append,hv,ite_true,run_bind,hFail,Bool.false_eq_true,
        ite_false,ih ht,List.append_assoc]
    · simp only [tryChronological,List.cons_append,hv,ite_false,ih ht]

/-- The positive condition used by the timed cut is the correct side
of the real chronological scanner: its output on the prefix is survival
(all those candidate-child calls failed). -/
theorem invokedAt_preceding_returns_true (get : O → V)
    (call : O → V → Program O V Bool) (threshold : V)
    (early late : List (O × V)) (o : O) (v : V)
    (h : invokedAt get call threshold (early ++ (o,v) :: late) early.length) :
    ((tryChronological call threshold early).run get).2 = true :=
  (run_tryChronological_iff call threshold get early).mpr
    ((invokedAt_append_iff get call threshold early late o v).mp h).2

end JSP960.BookJointSurvival.FirstRead


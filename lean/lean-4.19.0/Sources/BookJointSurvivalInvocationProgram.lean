module

public import BookJointSurvivalIntroductionTrace
public import BookSingleSurvivalActual
@[expose] public section

/-!
Exact instrumentation of the genuine chronological eager evaluator.
The second output is identical to the shared program; the first output
records executed invocations rather than candidate-clock reads.
-/

namespace JSP960.BookJointSurvival.InvocationProgram

open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
variable {O C V : Type*} [LinearOrder V]

def ordered (get : O → V) (catalog : List O) : List (O × V) :=
  (catalog.map fun o => (o,get o)).mergeSort fun x y => decide (x.2 ≤ y.2)

theorem fst_mem_of_ordered {get : O → V} {catalog : List O} {p : O × V}
    (h : p ∈ ordered get catalog) : p.1 ∈ catalog := by
  have hM := (List.mergeSort_perm _ _).mem_iff.mp h
  obtain ⟨o,ho,heq⟩ := List.mem_map.mp hM
  exact (congrArg Prod.fst heq) ▸ ho

/-- If a candidate is below the threshold it is invoked, whether or not
its child returns true. The trace records the invocation before recursing. -/
def runBatch (runChild : O → V → List (C × O) × Bool) (caller : C) (t : V) :
    List (O × V) → List (C × O) × Bool
  | [] => ([],true)
  | (o,v) :: rest =>
    if v < t then
      let child := runChild o v
      if child.2 then ((caller,o) :: child.1,false)
      else let later := runBatch runChild caller t rest
           ((caller,o) :: (child.1 ++ later.1),later.2)
    else runBatch runChild caller t rest

theorem runBatch_result
    (get : O → V) (runChild : O → V → List (C × O) × Bool)
    (call : O → V → Program O V Bool) (caller : C) (t : V) (os : List (O × V))
    (h : ∀ p ∈ os, (runChild p.1 p.2).2 = ((call p.1 p.2).run get).2) :
    (runBatch runChild caller t os).2 = ((tryChronological call t os).run get).2 := by
  induction os with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o,v⟩
    have he := h (o,v) (by simp)
    have hTail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    by_cases ht : v < t
    · cases hc : ((call o v).run get).2 <;>
        simp [runBatch,tryChronological,ht,run_bind,hc,he,Program.run,hTail]
    · simp [runBatch,tryChronological,ht,hTail]

/-- Same fuel, clock reading and sibling stopping as Eager.scanner. -/
def run (get : O → V) (catalog : C → List O) (next : O → C) :
    ℕ → C → V → List (C × O) × Bool
  | 0, _, _ => ([],true)
  | j+1, c, t => runBatch (fun o v => run get catalog next j (next o) v)
      c t (ordered get (catalog c))

theorem run_result (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (c : C) (t : V) :
    (run get catalog next fuel c t).2 =
      ((scanner (catalog ∘ next) fuel t (catalog c)).run get).2 := by
  induction fuel generalizing c t with
  | zero => rfl
  | succ k ih =>
    simp only [run,scanner,eagerStep,run_readAll]
    exact runBatch_result _ _ _ _ _ _ (fun p _ => ih (next p.1) p.2)

/-- Book instrumentation preserves the stop at the first failed root. -/
def runBook (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (threshold : V) : List C → List (C × O) × Bool
  | [] => ([],true)
  | c :: rest =>
    let first := run get catalog next fuel c threshold
    if first.2 then
      let later := runBook get catalog next fuel threshold rest
      (first.1 ++ later.1,later.2)
    else (first.1,false)

theorem runBook_result (get : O → V) (catalog : C → List O) (next : O → C)
    (fuel : ℕ) (threshold : V) (cs : List C) :
    (runBook get catalog next fuel threshold cs).2 =
      ((book (catalog ∘ next) fuel (cs.map fun c => (threshold,catalog c))).run get).2 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have he := run_result get catalog next fuel c threshold
    cases h : ((scanner (catalog ∘ next) fuel threshold (catalog c)).run get).2 <;>
      simp [runBook,book,run_bind,he,h,Program.run,ih]

end JSP960.BookJointSurvival.InvocationProgram

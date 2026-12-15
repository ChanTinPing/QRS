import BookSingleSurvivalCoupling
import Mathlib.Data.List.Sort

/-!
# Eager chronological occurrence scanner

Candidates are all read before looking at their values. Only candidates
strictly below the threshold are visited, in increasing clock order; the
first successful child stops the current call. In the original finite
hypergraph use as children all candidates at the two focus edges, omitting
only the current parent. A logical child carries its own address, while
the coupling's physical-type map forgets the occurrence address.

The rank theorem below is independent of a probabilistic error event.
It validates the fuel cutoff under a decreasing rank for the supplied
clocks and the exact single-call survival recurrence. Instantiating that
recurrence for a specific graph representation is a separate step.
-/

namespace JSP960.BookSingleSurvival.Eager

universe u v w z

variable {O : Type u} {V : Type w} {A : Type z} {B : Type v}

/-- Sequential program composition, retaining every read from the first part. -/
def bind (p : Program O V A) (k : A → Program O V B) : Program O V B :=
  match p with
  | .stop a => k a
  | .ask o f => .ask o (fun x => bind (f x) k)

theorem run_bind (p : Program O V A) (k : A → Program O V B) (get : O → V) :
    (bind p k).run get =
      ((p.run get).1 ++ ((k (p.run get).2).run get).1,
       ((k (p.run get).2).run get).2) := by
  induction p with
  | stop a => rfl
  | ask o f ih => simp [bind, Program.run, ih]

/-- Read the entire supplied list, before examining successes or order. -/
def readAll (k : List (O × V) → Program O V A) : List O → Program O V A
  | [] => k []
  | o :: os => .ask o fun v => readAll (fun vs => k ((o, v) :: vs)) os

theorem run_readAll (k : List (O × V) → Program O V A) (get : O → V)
    (os : List O) :
    (readAll k os).run get =
      (os ++ ((k (os.map (fun o => (o, get o)))).run get).1,
       ((k (os.map (fun o => (o, get o)))).run get).2) := by
  induction os generalizing k with
  | nil => rfl
  | cons o os ih => simp [readAll, Program.run, ih]

variable [LinearOrder V]

/-- Process a known ordered list, skipping candidates at or above the cutoff
and stopping as soon as a visited child returns true. -/
def tryChronological (call : O → V → Program O V Bool) (threshold : V) :
    List (O × V) → Program O V Bool
  | [] => .stop true
  | (o, v) :: os =>
    if v < threshold then
      bind (call o v) fun survives =>
        if survives then .stop false else tryChronological call threshold os
    else tryChronological call threshold os

theorem run_tryChronological_iff
    (call : O → V → Program O V Bool) (threshold : V)
    (get : O → V) (ordered : List (O × V)) :
    ((tryChronological call threshold ordered).run get).2 = true ↔
      ∀ pair ∈ ordered, pair.2 < threshold →
        ((call pair.1 pair.2).run get).2 = false := by
  induction ordered with
  | nil => simp [tryChronological, Program.run]
  | cons head tail ih =>
    rcases head with ⟨o, v⟩
    by_cases h : v < threshold
    · cases hc : ((call o v).run get).2 <;>
        simp [tryChronological, h, run_bind, hc, Program.run, ih, List.forall_mem_cons]
    · simp [tryChronological, h, ih, List.forall_mem_cons]

def eagerStep (call : O → V → Program O V Bool) (threshold : V)
    (candidates : List O) : Program O V Bool :=
  readAll (fun values =>
    tryChronological call threshold
      (values.mergeSort fun x y => decide (x.2 ≤ y.2))) candidates

/-- The next step really exposes even above-threshold and later-skipped
candidates. This trace prefix matters for the first-repeat detector. -/
theorem eagerStep_trace_prefix
    (call : O → V → Program O V Bool) (threshold : V) (candidates : List O)
    (get : O → V) :
    candidates <+: ((eagerStep call threshold candidates).run get).1 := by
  rw [eagerStep, run_readAll]
  exact List.prefix_append _ _

/-- Ordering affects which descendants are visited, but never whether a call
survives. Only the below-threshold children enter its success criterion. -/
theorem eagerStep_survives_iff
    (call : O → V → Program O V Bool) (threshold : V) (candidates : List O)
    (get : O → V) :
    ((eagerStep call threshold candidates).run get).2 = true ↔
      ∀ o ∈ candidates, get o < threshold → ((call o (get o)).run get).2 = false := by
  rw [eagerStep, run_readAll]
  simp only [run_tryChronological_iff]
  have hperm := List.mergeSort_perm (candidates.map (fun o => (o, get o)))
    (fun x y => decide (x.2 ≤ y.2))
  simp only [hperm.mem_iff, List.forall_mem_map, Prod.snd, Prod.fst]

/-- Depth-bounded singleton/paired recursion. Its next candidate list is
specified by the visited occurrence. Zero fuel has a chosen default;
it is irrelevant under the rank hypothesis below. -/
def scanner (children : O → List O) : Nat → V → List O → Program O V Bool
  | 0, _, _ => .stop true
  | j + 1, t, os => eagerStep (fun o v => scanner children j v (children o)) t os

theorem scanner_succ_survives_iff (children : O → List O)
    (j : Nat) (t : V) (os : List O) (get : O → V) :
    ((scanner children (j + 1) t os).run get).2 = true ↔
      ∀ o ∈ os, get o < t →
        ((scanner children j (get o) (children o)).run get).2 = false := by
  exact eagerStep_survives_iff _ _ _ _

/-- Exactness against a finite decreasing-rank recursion. The recurrence is
the chronological survival assertion to be checked in the underlying
greedy priority scan, not a probabilistic assertion. -/
theorem scanner_exact_of_rank (children : O → List O) (get : O → V)
    (rank : V → Nat) (target : V → List O → Prop)
    (hstepRank : ∀ o t, get o < t → rank (get o) < rank t)
    (hrec : ∀ t os, target t os ↔ ∀ o ∈ os, get o < t → ¬target (get o) (children o))
    (fuel : Nat) (t : V) (os : List O) (hfuel : rank t ≤ fuel) :
    ((scanner children fuel t os).run get).2 = true ↔ target t os := by
  induction fuel generalizing t os with
  | zero =>
    change true = true ↔ target t os
    rw [hrec]
    simp only [true_iff]
    intro o _ hof
    have h := hstepRank o t hof
    omega
  | succ k ih =>
    rw [scanner_succ_survives_iff, hrec]
    apply forall_congr'
    intro o
    apply imp_congr_right
    intro _
    apply imp_congr_right
    intro ht
    have hr := hstepRank o t ht
    have hb : rank (get o) ≤ k := by omega
    have haux := ih (get o) (children o) hb
    cases hp : ((scanner children k (get o) (children o)).run get).2
    · have hno : ¬target (get o) (children o) := by
        intro hyes
        have hcon := haux.mpr hyes
        rw [hp] at hcon
        cases hcon
      simp [hno]
    · have hyes : target (get o) (children o) := haux.mp hp
      simp [hyes]

/-- Book-wide program: run each root, stopping at the first unsuccessful
root. Roots are provided with their full candidate lists and thresholds. -/
def book (children : O → List O) (fuel : Nat) : List (V × List O) → Program O V Bool
  | [] => .stop true
  | (t, os) :: roots =>
      bind (scanner children fuel t os) fun survives =>
        if survives then book children fuel roots else .stop false

theorem book_survives_iff (children : O → List O) (fuel : Nat)
    (roots : List (V × List O)) (get : O → V) :
    ((book children fuel roots).run get).2 = true ↔
      ∀ root ∈ roots, ((scanner children fuel root.1 root.2).run get).2 = true := by
  induction roots with
  | nil => simp [book, Program.run]
  | cons root roots ih =>
    rcases root with ⟨t, os⟩
    cases h : ((scanner children fuel t os).run get).2 <;>
      simp [book, run_bind, h, Program.run, ih, List.forall_mem_cons]

/-- Genuine eager scans at shared physical types dominate the mass of
conflict-free ideal positive books. Both executions use this same program.
No assumption of independence of two root or candidate survival events
under the genuine scan appears. -/
theorem shared_eager_book_lower
    {K : Type v} [DecidableEq O] [DecidableEq K] [Fintype O] [Fintype K] [Fintype V]
    (kind : O → K) (children : O → List O) (fuel : Nat)
    (roots : List (V × List O)) (q : V → ℝ) (hq : ∀ z, 0 ≤ q z) :
    tapeEventMass q (fun x : Tape O K V =>
        ((book children fuel roots).run (fun o => x (.inl o))).2 = true ∧
        NoConflict kind ((book children fuel roots).run (fun o => x (.inl o))).1) ≤
      tapeEventMass q (fun x : Tape O K V =>
        ((book children fuel roots).run (fun o => x (.inr (kind o)))).2 = true) :=
  shared_success_ge_independent_on_noConflict kind (book children fuel roots) q hq
    (fun b => b = true)

end JSP960.BookSingleSurvival.Eager

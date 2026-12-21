module

public import RareQueryConditioning
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
@[expose] public section

/-!
# First repeats are witnessed by at most two occurrence blocks

One index represents one first-level candidate of one ideal queried root.
A logical occurrence coordinate is private to its block; its physical
triangle label need not be. A repetition of the same clock at the same
logical coordinate is not a comparison defect.

The tree below is a finite local scanner with real-tape tests allowed.
On a given tape its replay supplies all local reads in that block. The
global schedule may order or interleave the reads using other blocks.
What is needed from a concrete occurrence implementation is that on all
positive roots every global read belongs to its block's hypothetical
local replay. There is no assertion that the *global first time* of a
repeat, or its being the first one, is a two-block event.
-/

namespace JSP960.RareQueryWitness

universe u v c k

/-- A logical clock address and its physical triangle label. -/
abbrev Occurrence (Coord : Type c) (Kind : Type k) :=
  Coord × Kind

/-- A finite local comparison tree. A branch uses a predicate on this
block's tape alone. A concrete adaptive scanner must justify its branch
tests from its own allowed reads; that is not an abstract requirement
for the covering lemma. -/
inductive ScanTree (Ω : Type v) (Coord : Type c) (Kind : Type k)
  | stop (failure : Bool)
  | read (entry : Occurrence Coord Kind) (next : ScanTree Ω Coord Kind)
  | branch (test : Ω → Prop) (yes no : ScanTree Ω Coord Kind)

noncomputable def ScanTree.eval {Ω : Type v} {Coord : Type c} {Kind : Type k}
    (tape : Ω) : ScanTree Ω Coord Kind → List (Occurrence Coord Kind) × Bool
  | .stop failure => ([], failure)
  | .read entry next =>
    (entry :: (eval tape next).1, (eval tape next).2)
  | .branch test yes no => by
    classical
    exact if test tape then eval tape yes else eval tape no

/-- A tree is measurable when each of its local branch tests is. -/
def ScanTree.measurableTests {Ω : Type v} [MeasurableSpace Ω]
    {Coord : Type c} {Kind : Type k} : ScanTree Ω Coord Kind → Prop
  | .stop _ => True
  | .read _ next => next.measurableTests
  | .branch test yes no =>
    MeasurableSet {x | test x} ∧ yes.measurableTests ∧ no.measurableTests

theorem ScanTree.measurableSet_read {Ω : Type v} [MeasurableSpace Ω]
    {Coord : Type c} {Kind : Type k} (tree : ScanTree Ω Coord Kind)
    (hm : tree.measurableTests) (q : Occurrence Coord Kind) :
    MeasurableSet {x | q ∈ (tree.eval x).1} := by
  classical
  induction tree with
  | stop _ => simpa only [eval, List.not_mem_nil, Set.setOf_false] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))
  | read q' next ih =>
    by_cases h : q = q'
    · simp [eval, h]
    · simpa [eval, h] using ih hm
  | branch test yes no ihy ihn =>
    obtain ⟨ht, hy, hn⟩ := hm
    have heq : {x | q ∈ (eval x (branch test yes no)).1} =
        ({x | test x} ∩ {x | q ∈ (eval x yes).1}) ∪
        ({x | test x}ᶜ ∩ {x | q ∈ (eval x no).1}) := by
      ext x
      by_cases h : test x <;> simp [eval, h]
    rw [heq]
    exact (ht.inter (ihy hy)).union (ht.compl.inter (ihn hn))

/-- A read in a book-wide execution is tagged with the first-level block
that owns its occurrence coordinate. -/
structure Logged (I : Type u) (Coord : Type c) (Kind : Type k) where
  owner : I
  entry : Occurrence Coord Kind

variable {I : Type u} {Coord : Type c} {Kind : Type k} {Ω : I → Type v}

/-- Compare physical labels but distinguish occurrence addresses. -/
def Conflict (i j : I) (q r : Occurrence Coord Kind) : Prop :=
  q.2 = r.2 ∧ (i ≠ j ∨ q.1 ≠ r.1)

/-- A repeat at index `n` uses two genuine list positions with identical
physical types and genuinely different occurrence coordinates. -/
def RepeatAt (trace : List (Logged I Coord Kind)) (n : Nat) : Prop :=
  ∃ m : Nat, m < n ∧ ∃ earlier later : Logged I Coord Kind,
    getElem? trace m = some earlier ∧ getElem? trace n = some later ∧
      Conflict earlier.owner later.owner earlier.entry later.entry

def FirstRepeatAt (trace : List (Logged I Coord Kind)) (n : Nat) : Prop :=
  RepeatAt trace n ∧ ∀ m < n, ¬ RepeatAt trace m

theorem exists_firstRepeat {trace : List (Logged I Coord Kind)}
    (h : ∃ n, RepeatAt trace n) : ∃ n, FirstRepeatAt trace n := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hm => Nat.find_min h hm⟩

/-- Compatibility of the global trace with fixed local replays. This
does not assume that global order can be decided within two blocks. -/
def Replayable (trees : ∀ i, ScanTree (Ω i) Coord Kind) (x : ∀ i, Ω i)
    (trace : List (Logged I Coord Kind)) : Prop :=
  ∀ e ∈ trace, e.entry ∈ ((trees e.owner).eval (x e.owner)).1

theorem replayable_append
    {trees : ∀ i, ScanTree (Ω i) Coord Kind} {x : ∀ i, Ω i}
    {a b : List (Logged I Coord Kind)} (ha : Replayable trees x a)
    (hb : Replayable trees x b) : Replayable trees x (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

/-- Example implementation: do the candidate assays in any supplied order,
stopping on the first candidate which does not fail to delete its root.
The order may itself have been computed from all the tapes. -/
noncomputable def runOrder (trees : ∀ i, ScanTree (Ω i) Coord Kind)
    (x : ∀ i, Ω i) : List I → List (Logged I Coord Kind) × Bool
  | [] => ([], true)
  | i :: is =>
    let visit := (trees i).eval (x i)
    let here := visit.1.map (fun q => ⟨i, q⟩)
    if visit.2 then (here ++ (runOrder trees x is).1, (runOrder trees x is).2)
    else (here, false)

theorem runOrder_replayable (trees : ∀ i, ScanTree (Ω i) Coord Kind)
    (x : ∀ i, Ω i) (ord : List I) :
    Replayable trees x (runOrder trees x ord).1 := by
  classical
  induction ord with
  | nil => simp [Replayable, runOrder]
  | cons i is ih =>
    have hi : Replayable trees x (((trees i).eval (x i)).1.map (fun q => ⟨i, q⟩)) := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact hq
    cases h : ((trees i).eval (x i)).2
    · simpa [runOrder, h] using hi
    · simpa [runOrder, h] using replayable_append hi ih

theorem runOrder_positive_iff (trees : ∀ i, ScanTree (Ω i) Coord Kind)
    (x : ∀ i, Ω i) (ord : List I) :
    (runOrder trees x ord).2 = true ↔ ∀ i ∈ ord, ((trees i).eval (x i)).2 = true := by
  induction ord with
  | nil => simp [runOrder]
  | cons i is ih =>
    cases h : ((trees i).eval (x i)).2 <;>
      simp [runOrder, h, ih, List.forall_mem_cons]

variable [DecidableEq I]

/-- Select the two block owners, or just one if the owners coincide. -/
def pairSupport (i j : I) : Finset I := {i, j}

theorem pairSupport_card (i j : I) : (pairSupport i j).card ≤ 2 := by
  simpa [pairSupport] using Finset.card_insert_le i ({j} : Finset I)

def firstOwner (i j : I) : {a // a ∈ pairSupport i j} :=
  ⟨i, Finset.mem_insert_self _ _⟩

def secondOwner (i j : I) : {a // a ∈ pairSupport i j} :=
  ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩

/-- Run the two fixed local replays and check whether their read sets have
a pair of conflicting occurrence coordinates. If the blocks coincide,
one replay is used against itself with distinct coordinates. -/
def pairHit (trees : ∀ i, ScanTree (Ω i) Coord Kind) (i j : I)
    (y : ∀ a : {a // a ∈ pairSupport i j}, Ω a) : Prop :=
  ∃ q ∈ ((trees i).eval (y (firstOwner i j))).1,
    ∃ r ∈ ((trees j).eval (y (secondOwner i j))).1, Conflict i j q r

theorem firstRepeat_covered_by_fixed_pair
    (trees : ∀ i, ScanTree (Ω i) Coord Kind) (x : ∀ i, Ω i)
    {trace : List (Logged I Coord Kind)} (htrace : Replayable trees x trace)
    {n : Nat} (hn : FirstRepeatAt trace n) :
    ∃ i j : I,
      pairHit trees i j (RareQueryConditioning.selected (pairSupport i j) x) := by
  obtain ⟨m, hmn, earlier, later, he, hl, hc⟩ := hn.1
  exact ⟨earlier.owner, later.owner,
    earlier.entry, htrace earlier (List.mem_of_getElem? he),
    later.entry, htrace later (List.mem_of_getElem? hl), hc⟩

/-- Any repeated read has a covering witness; the local test is sufficient
for coverage but not asserted to reproduce the global first index. -/
theorem repeat_covered_by_fixed_pair
    (trees : ∀ i, ScanTree (Ω i) Coord Kind) (x : ∀ i, Ω i)
    {trace : List (Logged I Coord Kind)} (htrace : Replayable trees x trace)
    (hbad : ∃ n, RepeatAt trace n) :
    ∃ i j : I, pairHit trees i j (RareQueryConditioning.selected (pairSupport i j) x) := by
  obtain ⟨n, hn⟩ := exists_firstRepeat hbad
  exact firstRepeat_covered_by_fixed_pair trees x htrace hn

/-- For countable read labels (in particular finite graphs and finite or
natural occurrence indices), the two-block witness is measurable whenever
the local branch tests are measurable. The clock-tape spaces themselves
need not be countable. -/
theorem measurable_pairHit [∀ i, MeasurableSpace (Ω i)]
    [Countable Coord] [Countable Kind]
    (trees : ∀ i, ScanTree (Ω i) Coord Kind)
    (hm : ∀ i, (trees i).measurableTests) (i j : I) :
    MeasurableSet {y : (∀ a : {a // a ∈ pairSupport i j}, Ω a) | pairHit trees i j y} := by
  classical
  let E := fun (q r : Occurrence Coord Kind) =>
    {y : (∀ a : {a // a ∈ pairSupport i j}, Ω a) |
      q ∈ ((trees i).eval (y (firstOwner i j))).1 ∧
      r ∈ ((trees j).eval (y (secondOwner i j))).1 ∧ Conflict i j q r}
  have heq : {y | pairHit trees i j y} = ⋃ q, ⋃ r, E q r := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, pairHit, E]
    tauto
  rw [heq]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun r => ?_))
  by_cases h : Conflict i j q r
  · have h₁ := ((trees i).measurableSet_read (hm i) q).preimage
      (measurable_pi_apply (X := fun a : {a // a ∈ pairSupport i j} => Ω a) (firstOwner i j))
    have h₂ := ((trees j).measurableSet_read (hm j) r).preimage
      (measurable_pi_apply (X := fun a : {a // a ∈ pairSupport i j} => Ω a) (secondOwner i j))
    have he : E q r =
        ((fun y : (∀ a : {a // a ∈ pairSupport i j}, Ω a) => y (firstOwner i j)) ⁻¹'
          {x : Ω i | q ∈ ((trees i).eval x).1}) ∩
        ((fun y : (∀ a : {a // a ∈ pairSupport i j}, Ω a) => y (secondOwner i j)) ⁻¹'
          {x : Ω j | r ∈ ((trees j).eval x).1}) := by
      ext y
      simp only [E, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, h, and_true]
      rfl
    rw [he]
    exact h₁.inter h₂
  · simp [E, h]

/-- Each ordered pair (possibly diagonal) gives one fixed witness for the
conditioning API; the other blocks are absent from its type of tapes. -/
def localWitness (trees : ∀ i, ScanTree (Ω i) Coord Kind) (ij : I × I) :
    RareQueryConditioning.LocalWitness (Ω := Ω) :=
  ⟨pairSupport ij.1 ij.2, pairHit trees ij.1 ij.2⟩

variable [Fintype I] [∀ i, Fintype (Ω i)]

/-- The finite product-law lower bound extracted from a replayable positive
ideal execution. The row-level true coupling is used only in `hagree`:
if all candidates fail to delete their roots and there is no repeat, the
genuine execution succeeds. In particular neither true roots nor genuinely
shared clocks are made independent by this statement. -/
theorem relative_success_from_replay
    (trees : ∀ i, ScanTree (Ω i) Coord Kind)
    (w : ∀ i, Ω i → ℝ)
    (hn : ∀ i z, 0 ≤ w i z) (hw : ∀ i, ∑ z, w i z = 1)
    (trace : (∀ i, Ω i) → List (Logged I Coord Kind))
    (success : (∀ i, Ω i) → Prop)
    (b : ℝ) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hkeep : ∀ i, b ≤ RareQueryConditioning.retention w
      (fun i z => ((trees i).eval z).2 = true) i)
    (hreplay : ∀ x, (∀ i, ((trees i).eval (x i)).2 = true) →
      Replayable trees x (trace x))
    (hagree : ∀ x, (∀ i, ((trees i).eval (x i)).2 = true) →
      (¬ ∃ n, RepeatAt (trace x) n) → success x) :
    (∏ i, RareQueryConditioning.retention w
      (fun i z => ((trees i).eval z).2 = true) i) *
      (1 - ∑ ij : I × I, RareQueryConditioning.eventMass w
        (localWitness trees ij).hit / b ^ 2) ≤ RareQueryConditioning.eventMass w success := by
  classical
  refine RareQueryConditioning.relative_success_lower_of_two_block_witnesses
    (Finset.univ : Finset (I × I)) w _
    hn hw (fun i => hb.trans_le (hkeep i)) (localWitness trees)
    (fun x => ∃ n, RepeatAt (trace x) n) success
    (fun ij _ => pairSupport_card ij.1 ij.2) b hb hb₁
    (fun _ _ i _ => hkeep i) ?_ hagree
  intro x ha hbad
  obtain ⟨i, j, h⟩ := repeat_covered_by_fixed_pair trees x (hreplay x ha) hbad
  exact ⟨(i, j), Finset.mem_univ _, h⟩

end JSP960.RareQueryWitness

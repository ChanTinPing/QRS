module

public import BookSingleSurvivalBlockAssembly
public import BookSingleSurvivalReplay
@[expose] public section

/-!
# Concrete first-level block sets for an eager book

The block laws below use the canonical root-tag/ancestry addresses.
The local failure set and the local pair-conflict set are defined from
actual eager subtree replays, not from an abstract independence input.
-/

namespace JSP960.BookSingleSurvival.ConcreteBlocks

open MeasureTheory Set Eager Observable Catalog BlockAssembly
  ContinuousConditioning Replay TerminalInvariants RemovalProcess
open scoped BigOperators ENNReal

noncomputable section

universe u
variable {O : Type u}

section MeasurableDynamic

variable [Fintype O]

/-- A call threshold may be one of the queried clocks. Subtracting that
one clock from every value turns it into the fixed zero threshold without
changing comparisons or any eager reads. -/
theorem dynamic_scanner_event_measurable {X : Type*} [MeasurableSpace X]
    (children : O → List O) (fuel : Nat) (os : List O) (a : O)
    (get : X → O → ℝ) (hg : ∀ o, Measurable fun x => get x o)
    (event : (List O × Bool) → Prop) :
    MeasurableSet {x | event ((scanner children fuel (get x a) os).run (get x))} := by
  let shifted := fun x o => get x o - get x a
  have hs (x : X) :
      (scanner children fuel (get x a) os).run (get x) =
        (scanner children fuel 0 os).run (shifted x) :=
    scanner_congr children (get x) (shifted x)
      (fun o p => by simp [shifted]) fuel (get x a) 0 os (fun o => by simp [shifted])
  have hb (g : O → ℝ) :
      (book children fuel [(0, os)]).run g = (scanner children fuel 0 os).run g := by
    simp only [book, run_bind]
    generalize hh : (scanner children fuel 0 os).run g = pair
    rcases pair with ⟨reads, b⟩
    cases b <;> simp [Program.run]
  have he : {x | event ((scanner children fuel (get x a) os).run (get x))} =
      {x | event ((book children fuel [(0, os)]).run (shifted x))} := by
    ext x
    simp only [Set.mem_ofPred_eq, hb, hs]
  rw [he]
  exact book_run_event_measurable children fuel [(0, os)] shifted
    (fun o => (hg o).sub (hg a)) event

end MeasurableDynamic

section Concrete

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
variable [Fintype Root] [DecidableEq Root]

local instance : DecidableEq Offer := Classical.decEq _

abbrev Owner (Root : Type u) (os : List Offer) :=
  Root × Option (OfferType os)

abbrev TapeAt (i : Owner Root os) :=
  BlockTape (firstBlock (Root := Root) (g := g) (os := os) (L := L)) i

/-- Arbitrary extension by zero outside a block. The previous locality
lemma proves this has no effect on a local replay or candidate outcome. -/
def extendBlock (i : Owner Root os) (y : TapeAt (g := g) (L := L) i) :
    Address Root g os L → ℝ :=
  fun o => if h : firstBlock o = i then y ⟨o, h⟩ else 0

omit [Fintype Root] in
theorem extend_coord_measurable (i : Owner Root os) (o : Address Root g os L) :
    Measurable (fun y : TapeAt (g := g) (L := L) i => extendBlock i y o) := by
  by_cases he : firstBlock o = i
  · simpa [extendBlock, he] using (measurable_pi_apply
      (⟨o, he⟩ : {p : Address Root g os L // firstBlock p = i}))
  · simp [extendBlock, he, measurable_const]

omit [Fintype Root] in
theorem extend_matches_flatten
    (x : ∀ i : Owner Root os, TapeAt (g := g) (L := L) i)
    (i : Owner Root os) (o : Address Root g os L) (he : firstBlock o = i) :
    extendBlock i (x i) o = flatten firstBlock x o := by
  subst i
  simp [flatten, extendBlock]

/-- Local candidate failure set at a specified first-level address. -/
def failureAt (o : Address Root g os L) (fuel : Nat) (cutoff : ℝ) :
    Set (TapeAt (g := g) (L := L) (firstBlock o)) :=
  {y | extendBlock (firstBlock o) y o < cutoff →
    ((callScan (nextCall o) fuel (extendBlock (firstBlock o) y o)).run
      (extendBlock (firstBlock o) y)).2 = false}

theorem failureAt_measurable (o : Address Root g os L) (fuel : Nat) (cutoff : ℝ) :
    MeasurableSet (failureAt o fuel cutoff) := by
  have hlt : MeasurableSet {y : TapeAt (g := g) (L := L) (firstBlock o) |
      extendBlock (firstBlock o) y o < cutoff} :=
    measurableSet_lt (extend_coord_measurable _ o) measurable_const
  have hrun := dynamic_scanner_event_measurable (fun q => catalog (nextCall q)) fuel
    (catalog (nextCall o)) o (extendBlock (firstBlock o)) (extend_coord_measurable _)
    (fun r => r.2 = false)
  have hset : failureAt o fuel cutoff =
      {y | extendBlock (firstBlock o) y o < cutoff}ᶜ ∪
      {y | ((callScan (nextCall o) fuel (extendBlock (firstBlock o) y o)).run
        (extendBlock (firstBlock o) y)).2 = false} := by
    ext y
    simp only [failureAt, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  rw [hset]
  exact hlt.compl.union hrun

/-- The local failure set after assigning the possible first-level owner.
Owners not present in the planned root catalogs are unconstrained. -/
def blockKeep (tags : List Root) (focus : Root → Finset (HostEdge g))
    (fuel : Nat) (cutoff : ℝ) (i : Owner Root os) : Set (TapeAt (g := g) (L := L) i) := by
  classical
  exact match i with
    | (r, none) => univ
    | (r, some T) =>
      let o : Address Root g os L := (rootCall r (focus r), T)
      if r ∈ tags ∧ o ∈ catalog (rootCall r (focus r)) then failureAt o fuel cutoff else univ

theorem blockKeep_measurable (tags : List Root) (focus : Root → Finset (HostEdge g))
    (fuel : Nat) (cutoff : ℝ) (i : Owner Root os) :
    MeasurableSet (blockKeep (L := L) tags focus fuel cutoff i) := by
  classical
  rcases i with ⟨r, cont⟩
  cases cont with
  | none => exact MeasurableSet.univ
  | some T =>
    let o : Address Root g os L := (rootCall r (focus r), T)
    change MeasurableSet (if r ∈ tags ∧ o ∈ catalog (rootCall r (focus r))
      then failureAt o fuel cutoff else univ)
    by_cases hroot : r ∈ tags ∧ o ∈ catalog (rootCall r (focus r))
    · rw [ite_eq_left hroot]
      exact failureAt_measurable _ _ _
    · rw [ite_eq_right hroot]
      exact MeasurableSet.univ

omit [Fintype Root] in
theorem failureAt_eval
    (r : Root) (focus : Finset (HostEdge g)) (T : OfferType os)
    (fuel : Nat) (hf : fuel ≤ L) (cutoff : ℝ)
    (x : ∀ i : Owner Root os, TapeAt (g := g) (L := L) i) :
    let o : Address Root g os L := (rootCall r focus, T)
    x (r, some T) ∈ failureAt o fuel cutoff ↔
      flatten firstBlock x o < cutoff →
        ((callScan (nextCall o) fuel (flatten firstBlock x o)).run (flatten firstBlock x)).2 = false := by
  let o : Address Root g os L := (rootCall r focus, T)
  have ho : firstBlock o = (r, some T) := rfl
  have hlo := (localReplay_congr r focus T fuel hf
    (extendBlock (r, some T) (x (r, some T))) (flatten firstBlock x)
    (fun q he => extend_matches_flatten x (r, some T) q he)).2
  have hclock := extend_matches_flatten x (r, some T) o ho
  change (extendBlock (r, some T) (x (r, some T)) o < cutoff →
      ((callScan (nextCall o) fuel (extendBlock (r, some T) (x (r, some T)) o)).run
        (extendBlock (r, some T) (x (r, some T)))).2 = false) ↔
    (flatten firstBlock x o < cutoff →
      ((callScan (nextCall o) fuel (flatten firstBlock x o)).run (flatten firstBlock x)).2 = false)
  change (callScan (nextCall o) fuel (extendBlock (r, some T) (x (r, some T)) o)).run
    (extendBlock (r, some T) (x (r, some T))) =
      (callScan (nextCall o) fuel (flatten firstBlock x o)).run (flatten firstBlock x) at hlo
  rw [hlo, hclock]

omit [Fintype Root] in
/-- Concrete positivity as the exact product rectangle of local block
failures, with no hypothesis of conditional factorization. -/
theorem book_positive_iff_blockKeep
    (tags : List Root) (focus : Root → Finset (HostEdge g)) (cutoff : ℝ) (fuel : Nat)
    (hf : fuel ≤ L)
    (x : ∀ i : Owner Root os, TapeAt (g := g) (L := L) i) :
    ((book (fun o => catalog (nextCall o)) (fuel + 1)
      (rootInput tags focus cutoff)).run (flatten firstBlock x)).2 = true ↔
      x ∈ allKeep (blockKeep tags focus fuel cutoff) := by
  classical
  rw [canonical_book_positive_iff]
  unfold allKeep
  rw [Set.mem_univ_pi]
  constructor
  · intro ha i
    rcases i with ⟨r, option⟩
    cases option with
    | none => exact Set.mem_univ _
    | some T =>
      let o : Address Root g os L := (rootCall r (focus r), T)
      change x (r, some T) ∈ (if r ∈ tags ∧ o ∈ catalog (rootCall r (focus r))
        then failureAt o fuel cutoff else univ)
      by_cases hroot : r ∈ tags ∧ o ∈ catalog (rootCall r (focus r))
      · rw [ite_eq_left hroot]
        exact (failureAt_eval r (focus r) T fuel hf cutoff x).mpr (ha r hroot.1 _ hroot.2)
      · rw [ite_eq_right hroot]
        exact Set.mem_univ _
  · intro ha r hr o ho
    rcases o with ⟨c, T⟩
    have hc : c = rootCall r (focus r) := (catalog_mem.mp ho).1
    subst c
    have hk := ha (r, some T)
    change x (r, some T) ∈ (if r ∈ tags ∧ (rootCall r (focus r), T) ∈
      catalog (rootCall r (focus r)) then failureAt (rootCall r (focus r), T) fuel cutoff else univ) at hk
    have hroot : r ∈ tags ∧ (rootCall r (focus r), T) ∈
      catalog (rootCall r (focus r)) := ⟨hr, ho⟩
    rw [ite_eq_left hroot] at hk
    exact (failureAt_eval r (focus r) T fuel hf cutoff x).mp hk

abbrev Arm (Root : Type u) (os : List Offer) := Root × OfferType os

def armOwner (a : Arm Root os) : Owner Root os := (a.1, some a.2)

def armAddress (focus : Root → Finset (HostEdge g)) (a : Arm Root os) :
    Address Root g os L :=
  (rootCall a.1 (focus a.1), a.2)

def armReads (focus : Root → Finset (HostEdge g)) (fuel : Nat) (a : Arm Root os)
    (x : TapeAt (g := g) (L := L) (armOwner a)) : List (Address Root g os L) :=
  localReplay (armAddress focus a) fuel (extendBlock (armOwner a) x)

theorem armReads_measurable (focus : Root → Finset (HostEdge g))
    (fuel : Nat) (a : Arm Root os) (q : Address Root g os L) :
    MeasurableSet {x | q ∈ armReads focus fuel a x} := by
  classical
  let o : Address Root g os L := armAddress focus a
  by_cases h : q = o
  · simp [armReads, localReplay, h, o]
  · change MeasurableSet {x | q ∈ o ::
      ((callScan (nextCall o) fuel (extendBlock (armOwner a) x o)).run
      (extendBlock (armOwner a) x)).1}
    simp only [List.mem_cons, h, false_or]
    exact dynamic_scanner_event_measurable (fun z => catalog (nextCall z))
      fuel (catalog (nextCall o)) o (extendBlock (armOwner a))
      (extend_coord_measurable _) (fun r => q ∈ r.1)

def armPairSupport (a d : Arm Root os) : Finset (Owner Root os) :=
  {armOwner a, armOwner d}

def armSlot₁ (a d : Arm Root os) : {i // i ∈ armPairSupport a d} :=
  ⟨armOwner a, Finset.mem_insert_self _ _⟩

def armSlot₂ (a d : Arm Root os) : {i // i ∈ armPairSupport a d} :=
  ⟨armOwner d, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- Conflict of two fixed hypothetical arm replays. No knowledge of the
global first-repeat index is used by the test. -/
def armPairHit (focus : Root → Finset (HostEdge g)) (fuel : Nat)
    (a d : Arm Root os)
    (x : ∀ i : {i // i ∈ armPairSupport a d}, TapeAt (g := g) (L := L) i.1) : Prop :=
  ∃ q ∈ armReads focus fuel a (x (armSlot₁ a d)),
    ∃ r ∈ armReads focus fuel d (x (armSlot₂ a d)), q.2.1 = r.2.1 ∧ q ≠ r

theorem armPairHit_measurable (focus : Root → Finset (HostEdge g))
    (fuel : Nat) (a d : Arm Root os) :
    MeasurableSet {x : (∀ i : {i // i ∈ armPairSupport a d}, TapeAt (g := g) (L := L) i.1) |
      armPairHit focus fuel a d x} := by
  classical
  let Y := ∀ i : {i // i ∈ armPairSupport a d}, TapeAt (g := g) (L := L) i.1
  let s := fun q r : Address Root g os L =>
    if q.2.1 = r.2.1 ∧ q ≠ r then
      ((fun x : Y => x (armSlot₁ a d)) ⁻¹' {y | q ∈ armReads focus fuel a y}) ∩
      ((fun x : Y => x (armSlot₂ a d)) ⁻¹' {y | r ∈ armReads focus fuel d y})
    else ∅
  have he : {x : Y | armPairHit focus fuel a d x} = ⋃ q, ⋃ r, s q r := by
    ext x
    simp only [armPairHit, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, r, hr, h⟩
      refine ⟨q, r, ?_⟩
      dsimp only [s]
      rw [ite_eq_left h]
      exact ⟨hq, hr⟩
    · rintro ⟨q, r, h⟩
      by_cases he' : q.2.1 = r.2.1 ∧ q ≠ r
      · dsimp only [s] at h
        rw [ite_eq_left he'] at h


        exact ⟨q, h.1, r, h.2, he'⟩
      · dsimp only [s] at h
        rw [ite_eq_right he'] at h
        exact False.elim h
  rw [he]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun r => ?_))
  by_cases he' : q.2.1 = r.2.1 ∧ q ≠ r
  · simp only [s, ite_eq_left he']
    exact ((armReads_measurable focus fuel a q).preimage
      (measurable_pi_apply (X := fun i : {i // i ∈ armPairSupport a d} => TapeAt i.1) (armSlot₁ a d))).inter
      ((armReads_measurable focus fuel d r).preimage
        (measurable_pi_apply (X := fun i : {i // i ∈ armPairSupport a d} => TapeAt i.1) (armSlot₂ a d)))
  · dsimp only [s]
    rw [ite_eq_right he']
    exact MeasurableSet.empty

def armWitness (focus : Root → Finset (HostEdge g)) (fuel : Nat)
    (ad : Arm Root os × Arm Root os) :
    PairWitness (X := TapeAt (Root := Root) (g := g) (os := os) (L := L)) :=
  ⟨armPairSupport ad.1 ad.2, {x | armPairHit focus fuel ad.1 ad.2 x},
    armPairHit_measurable focus fuel ad.1 ad.2⟩

theorem armWitness_two (focus : Root → Finset (HostEdge g)) (fuel : Nat)
    (ad : Arm Root os × Arm Root os) :
    (armWitness (L := L) focus fuel ad).support.card ≤ 2 := by
  simpa [armWitness, armPairSupport] using
    Finset.card_insert_le (armOwner ad.1) ({armOwner ad.2} : Finset (Owner Root os))


def usedArm (tags : List Root) (focus : Root → Finset (HostEdge g))
    (a : Arm Root os) : Prop :=
  a.1 ∈ tags ∧ armAddress (L := L) focus a ∈ catalog (rootCall a.1 (focus a.1))

omit [Fintype Root] [DecidableEq Root] in
/-- Only valid first-level candidates on known roots occur in the cover. -/
theorem valid_replay_cover (tags : List Root) (focus : Root → Finset (HostEdge g))
    (cutoff : ℝ) (fuel : Nat) (x : Address Root g os L → ℝ)
    (q : Address Root g os L)
    (hq : q ∈ ((book (fun o => catalog (nextCall o)) (fuel + 1)
        (rootInput tags focus cutoff)).run x).1) :
    ∃ a : Arm Root os, usedArm (L := L) tags focus a ∧
        q ∈ localReplay (armAddress focus a) fuel x := by
  obtain ⟨root, hroot, hr⟩ := book_trace_cover _ _ _ _ _ hq
  obtain ⟨r, hrt, rfl⟩ := List.mem_map.mp hroot
  change q ∈ ((eagerStep (fun o v => callScan (nextCall o) fuel v)
      cutoff (catalog (rootCall r (focus r)))).run x).1 at hr
  rcases eagerStep_trace_cover _ _ _ _ _ hr with hc | ⟨o, ho, hdesc⟩
  · obtain ⟨cq, T⟩ := q
    have he : cq = rootCall r (focus r) := (catalog_mem.mp hc).1
    subst cq
    exact ⟨(r, T), ⟨hrt, hc⟩, List.mem_cons_self⟩
  · obtain ⟨co, T⟩ := o
    have he : co = rootCall r (focus r) := (catalog_mem.mp ho).1
    subst co
    exact ⟨(r, T), ⟨hrt, ho⟩, List.mem_cons_of_mem _ hdesc⟩

/-- The finite family of actual active arm pairs. Many pair witnesses
can overlap; their masses will be added by a union bound. -/
def usedPairs (tags : List Root) (focus : Root → Finset (HostEdge g)) :
    Finset (Arm Root os × Arm Root os) := by
  classical
  exact Finset.univ.filter (fun a => usedArm (L := L) tags focus a.1 ∧ usedArm (L := L) tags focus a.2)

/-- Transfer each hypothetical replay on the flattened full tape to its
own fixed local block. Thus the measurable pair tests cover every real
conflict of the ideal log. -/
theorem armWitness_covers (tags : List Root) (focus : Root → Finset (HostEdge g))
    (cutoff : ℝ) (fuel : Nat) (hf : fuel ≤ L)
    (x : ∀ i : Owner Root os, TapeAt (g := g) (L := L) i)
    (hbad : ¬NoConflict (fun o : Address Root g os L => o.2)
      ((book (fun o => catalog (nextCall o)) (fuel + 1)
        (rootInput tags focus cutoff)).run (flatten firstBlock x)).1) :
    ∃ ad ∈ usedPairs (L := L) tags focus, x ∈ (armWitness focus fuel ad).event := by
  classical
  unfold NoConflict at hbad
  push Not at hbad
  obtain ⟨a, haa, d, hdd, hk, hne⟩ := hbad
  obtain ⟨⟨r, T⟩, hr, ha⟩ := valid_replay_cover tags focus cutoff fuel (flatten firstBlock x) a haa
  obtain ⟨⟨s, U⟩, hs, hd⟩ := valid_replay_cover tags focus cutoff fuel (flatten firstBlock x) d hdd
  have he : a.2.1 = d.2.1 := congrArg Subtype.val hk
  have local₁ := (localReplay_congr r (focus r) T fuel hf
    (extendBlock (r, some T) (x (r, some T))) (flatten firstBlock x)
    (fun q hq => extend_matches_flatten x (r, some T) q hq)).1
  have local₂ := (localReplay_congr s (focus s) U fuel hf
    (extendBlock (s, some U) (x (s, some U))) (flatten firstBlock x)
    (fun q hq => extend_matches_flatten x (s, some U) q hq)).1
  refine ⟨((r, T), (s, U)), ?_, a, ?_, d, ?_, he, hne⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hs⟩
  · change a ∈ armReads focus fuel (r, T) (x (r, some T))
    unfold armReads armAddress armOwner
    rw [local₁]
    exact ha
  · change d ∈ armReads focus fuel (s, U) (x (s, some U))
    unfold armReads armAddress armOwner
    rw [local₂]
    exact hd

/-- Concrete relative lower bound for one growing book at a fixed host.
Both the product failure sets and the covering witness events are now
the actual canonical eager replays. A quantitative estimate on these
unconditional witness masses (or an upper bound by geometric witnesses)
is the remaining probabilistic input. -/
theorem canonical_book_relative_lower
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (tags : List Root) (focus : Root → Finset (HostEdge g))
    (cutoff : ℝ) (fuel : Nat) (hf : fuel ≤ L)
    (b : ℝ≥0∞) (hb : b ≠ 0) (hb₁ : b ≤ 1)
    (hkeep : ∀ i : Owner Root os,
      b ≤ (Measure.pi (fun _ : {q : Address Root g os L // firstBlock q = i} => μ))
        (blockKeep tags focus fuel cutoff i)) :
    (Measure.pi (fun i : Owner Root os => Measure.pi
        (fun _ : {q : Address Root g os L // firstBlock q = i} => μ)))
      (allKeep (blockKeep tags focus fuel cutoff)) *
      (1 - ∑ ad ∈ usedPairs (L := L) tags focus,
        (Measure.pi (fun i : Owner Root os => Measure.pi
          (fun _ : {q : Address Root g os L // firstBlock q = i} => μ)))
          (armWitness focus fuel ad).event / b ^ 2) ≤
    (Measure.pi (fun _ : OfferType os => μ))
      {x : OfferType os → ℝ | ((book (fun o => catalog (nextCall o)) (fuel + 1)
        (rootInput (L := L) tags focus cutoff)).run (fun o => x o.2)).2 = true} := by
  classical
  refine book_lower_of_block_witnesses μ (firstBlock (Root := Root) (g := g) (os := os) (L := L))
    (fun o => o.2) (fun o => catalog (nextCall o)) (fuel + 1) (rootInput tags focus cutoff)
    (blockKeep tags focus fuel cutoff) (blockKeep_measurable tags focus fuel cutoff)
    (fun i => ne_of_gt ((bot_lt_iff_ne_bot.mpr hb).trans_le (hkeep i))) 
    (book_positive_iff_blockKeep tags focus cutoff fuel hf)
    (usedPairs tags focus) (armWitness focus fuel) (fun ad _ => armWitness_two focus fuel ad)
    b hb₁ (fun _ _ i _ => hkeep i) ?_
  exact fun x _ h => armWitness_covers tags focus cutoff fuel hf x h

end Concrete
end

end JSP960.BookSingleSurvival.ConcreteBlocks

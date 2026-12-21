module

public import BookSingleSurvivalContinuous
public import BookSingleSurvivalEager
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
@[expose] public section

/-!
# Observable order controls the eager no-repeat coupling

A first-conflict plan is computed from the ideal logical log, not from an
unobserved real clock. The eager scanner's log and result depend only on
comparisons of clock coordinates with each other and with the prescribed
root thresholds. Thus its finite-valued permutation plan is measurable
for continuous clock vectors; no regularity of a general arbitrary
branching function is silently assumed.
-/

namespace JSP960.BookSingleSurvival.Observable

open _root_.JSP960.BookSingleSurvival.Continuous Eager MeasureTheory Set

universe u v

variable {O : Type u} {K : Type v}
section Plan
variable [DecidableEq O] [DecidableEq K]

/-- Ignore repeat reads of the same address, and stop at the first repeat
across different addresses. This plan depends only on the ideal log. -/
def tracePlan (kind : O → K) :
    List O → Seen O K → Equiv.Perm (O ⊕ K)
  | [], _ => Equiv.refl _
  | o :: os, s =>
    match s (kind o) with
    | none => (tracePlan kind os (remember s (kind o) o)).trans
      (Equiv.swap (Sum.inl o) (Sum.inr (kind o)))
    | some p => if p = o then tracePlan kind os s else Equiv.refl _

theorem encodePlan_eq_tracePlan_aux {V A : Type*} (kind : O → K)
    (P : Program O V A) (s : Seen O K) (x : Tape O K V)
    (original : O → V) (ha : Agrees kind s original x) :
    encodePlan kind P s x = tracePlan kind (P.run original).1 s := by
  induction P generalizing s x with
  | stop a => rfl
  | ask o next ih =>
    cases hcur : s (kind o) with
    | none =>
      have hv := (ha o).1 hcur
      simp only [encodePlan, hcur, Program.run, tracePlan, hv]
      rw [ih (original o) _ _ (agrees_remember kind s original x o ha hcur)]
    | some p =>
      by_cases hp : p = o
      · subst p
        have hv := (ha o).2 hcur
        simp only [encodePlan, hcur, Program.run, tracePlan, ite_true, hv]
        exact ih (original o) s x ha
      · simp [encodePlan, tracePlan, Program.run, hcur, hp]

theorem encodePlan_eq_tracePlan {V A : Type*} (kind : O → K)
    (P : Program O V A) (x : Tape O K V) :
    encodePlan kind P (fun _ => none) x =
      tracePlan kind (P.run (fun o => x (.inl o))).1 (fun _ => none) := by
  apply encodePlan_eq_tracePlan_aux
  intro o
  simp

end Plan

section Scanner
variable {V : Type*} [LinearOrder V]

/-- The chronological routine's log and answer only need the below-threshold
comparisons and the semantic equality of called children. -/
theorem chronological_congr (call : O → V → Program O V Bool)
    (g₁ g₂ : O → V) (t₁ t₂ : V) (ord : List O)
    (hbelow : ∀ o ∈ ord, g₁ o < t₁ ↔ g₂ o < t₂)
    (hcall : ∀ o ∈ ord, ((call o (g₁ o)).run g₁) = ((call o (g₂ o)).run g₂)) :
    (tryChronological call t₁ (ord.map (fun o => (o, g₁ o)))).run g₁ =
      (tryChronological call t₂ (ord.map (fun o => (o, g₂ o)))).run g₂ := by
  induction ord with
  | nil => rfl
  | cons o os ih =>
    have htail := ih (fun i hm => hbelow i (List.mem_cons_of_mem _ hm))
      (fun i hm => hcall i (List.mem_cons_of_mem _ hm))
    have ht := hbelow o (by simp)
    by_cases hb : g₁ o < t₁
    · have hb' := ht.mp hb
      simp only [List.map_cons, tryChronological, hb, hb', ite_true, run_bind]
      rw [hcall o (by simp)]
      cases ((call o (g₂ o)).run g₂).2 <;> simp [htail, Program.run]
    · have hb' : ¬g₂ o < t₂ := fun hh => hb (ht.mpr hh)
      simpa only [List.map_cons, tryChronological, hb, hb', ite_false] using htail

/-- Common comparisons on all tape addresses and against the root
threshold force the same eager read log and answer. -/
theorem scanner_congr (children : O → List O) (g₁ g₂ : O → V)
    (hord : ∀ o p, g₁ o ≤ g₁ p ↔ g₂ o ≤ g₂ p)
    (fuel : Nat) (t₁ t₂ : V) (os : List O)
    (hbelow : ∀ o, g₁ o < t₁ ↔ g₂ o < t₂) :
    (scanner children fuel t₁ os).run g₁ = (scanner children fuel t₂ os).run g₂ := by
  induction fuel generalizing t₁ t₂ os with
  | zero => rfl
  | succ j ih =>
    have hr : (fun o p => decide (g₁ o ≤ g₁ p)) = (fun o p => decide (g₂ o ≤ g₂ p)) := by
      funext o p
      by_cases hb : g₁ o ≤ g₁ p
      · simp [hb, (hord o p).mp hb]
      · have hn : ¬g₂ o ≤ g₂ p := fun h => hb ((hord o p).mpr h)
        simp [hb, hn]
    have hsort (g : O → V) :
        (os.map (fun o => (o, g o))).mergeSort (fun x y => decide (x.2 ≤ y.2)) =
          (os.mergeSort (fun o p => decide (g o ≤ g p))).map (fun o => (o, g o)) :=
      (List.map_mergeSort (f := fun o : O => (o, g o))
        (r := fun o p => decide (g o ≤ g p))
        (s := fun x y : O × V => decide (x.2 ≤ y.2))
        (fun _ _ _ _ => rfl)).symm
    simp only [scanner, eagerStep, run_readAll, hsort, hr]
    have ht := chronological_congr (fun o v => scanner children j v (children o))
      g₁ g₂ t₁ t₂ (os.mergeSort (fun o p => decide (g₂ o ≤ g₂ p)))
      (fun o _ => hbelow o) (fun o _ => ih (g₁ o) (g₂ o) (children o)
        (fun p => by
          rw [lt_iff_not_ge, lt_iff_not_ge]
          exact not_congr (hord o p)))
    rw [ht]

theorem book_congr (children : O → List O) (g₁ g₂ : O → V)
    (hord : ∀ o p, g₁ o ≤ g₁ p ↔ g₂ o ≤ g₂ p)
    (fuel : Nat) (roots : List (V × List O))
    (hbelow : ∀ root ∈ roots, ∀ o, g₁ o < root.1 ↔ g₂ o < root.1) :
    (book children fuel roots).run g₁ = (book children fuel roots).run g₂ := by
  induction roots with
  | nil => rfl
  | cons root roots ih =>
    rcases root with ⟨t, os⟩
    have ht := scanner_congr children g₁ g₂ hord fuel t t os (hbelow (t, os) (by simp))
    have htail := ih (fun root hm => hbelow root (List.mem_cons_of_mem _ hm))
    simp only [book, run_bind]
    rw [ht]
    cases ((scanner children fuel t os).run g₂).2 <;> simp [htail, Program.run]

end Scanner

/-- The finite comparison summary, including root thresholds. -/
noncomputable def signature {T : Type*} (threshold : T → ℝ) (get : O → ℝ) :
    (O → O → Bool) × (T → O → Bool) := by
  classical
  exact (fun o p => decide (get o ≤ get p), fun t o => decide (get o < threshold t))

private theorem measurableSet_decide_eq {X : Type*} [MeasurableSpace X]
    (p : X → Prop) [DecidablePred p] (hp : MeasurableSet {x | p x}) (b : Bool) :
    MeasurableSet {x | decide (p x) = b} := by
  cases b
  · convert hp.compl using 1
    ext x
    simp
  · convert hp using 1
    ext x
    simp

theorem signature_fiber_measurable
    {X T : Type*} [MeasurableSpace X] [Countable O] [Countable T]
    (threshold : T → ℝ) (g : X → O → ℝ)
    (hg : ∀ o, Measurable fun x => g x o)
    (s : (O → O → Bool) × (T → O → Bool)) :
    MeasurableSet {x | signature threshold (g x) = s} := by
  classical
  let A := fun o p => {x : X | decide (g x o ≤ g x p) = s.1 o p}
  let B := fun t o => {x : X | decide (g x o < threshold t) = s.2 t o}
  have he : {x | signature threshold (g x) = s} =
      (⋂ o, ⋂ p, A o p) ∩ (⋂ t, ⋂ o, B t o) := by
    rcases s with ⟨s₁, s₂⟩
    ext x
    simp [signature, A, B, funext_iff, Prod.mk.injEq]
  rw [he]
  exact (MeasurableSet.iInter (fun o => MeasurableSet.iInter (fun p =>
    measurableSet_decide_eq _ (measurableSet_le (hg o) (hg p)) _))).inter
    (MeasurableSet.iInter (fun t => MeasurableSet.iInter (fun o =>
      measurableSet_decide_eq _ (measurableSet_lt (hg o) measurable_const) _)))

/-- Any event constant on the countably many measurable fibers is itself
measurable; no measurability hypothesis on an arbitrary output predicate
is necessary for a finite comparison summary. -/
private theorem fiber_event_measurable {X S : Type*} [MeasurableSpace X] [Countable S]
    (summary : X → S) (hsummary : ∀ s, MeasurableSet {x | summary x = s})
    (event : X → Prop) (hinv : ∀ x y, summary x = summary y → (event x ↔ event y)) :
    MeasurableSet {x | event x} := by
  classical
  let T := fun s => if ∃ x, summary x = s ∧ event x then {x | summary x = s} else ∅
  have hT : {x | event x} = ⋃ s, T s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨summary x, by simp [T, show ∃ y, summary y = summary x ∧ event y from
        ⟨x, rfl, hx⟩]⟩
    · rintro ⟨s, hs⟩
      by_cases h : ∃ y, summary y = s ∧ event y
      · obtain ⟨y, hy, hey⟩ := h
        have hx : summary x = s := by simpa [T, show ∃ y, summary y = s ∧ event y from
          ⟨y, hy, hey⟩] using hs
        exact (hinv x y (hx.trans hy.symm)).mpr hey
      · simp [T, h] at hs
  rw [hT]
  exact MeasurableSet.iUnion (fun s => by
    by_cases h : ∃ x, summary x = s ∧ event x
    · simpa [T, h] using hsummary s
    · simp [T, h])

/-- Measurability of any book log or answer event, with finitely many
logical addresses and coordinatewise measurable continuous input. -/
theorem book_run_event_measurable
    {X : Type*} [MeasurableSpace X] [Fintype O]
    (children : O → List O) (fuel : Nat) (roots : List (ℝ × List O))
    (g : X → O → ℝ) (hg : ∀ o, Measurable fun x => g x o)
    (E : (List O × Bool) → Prop) :
    MeasurableSet {x | E ((book children fuel roots).run (g x))} := by
  classical
  let T := {r // r ∈ roots.toFinset}
  let f : T → ℝ := fun r => r.1.1
  apply fiber_event_measurable (fun x => signature f (g x))
    (fun s => signature_fiber_measurable f g hg s)
  intro x y hp
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  have hord (o p : O) : g x o ≤ g x p ↔ g y o ≤ g y p := by
    have he := congrFun (congrFun h₁ o) p
    simpa only [signature, decide_eq_decide] using he
  have hroot (root : ℝ × List O) (hr : root ∈ roots) (o : O) :
      g x o < root.1 ↔ g y o < root.1 := by
    let r : T := ⟨root, List.mem_toFinset.mpr hr⟩
    have he := congrFun (congrFun h₂ r) o
    simpa only [signature, r, f, decide_eq_decide] using he
  rw [book_congr children (g x) (g y) hord fuel roots hroot]

variable [DecidableEq O] [DecidableEq K] [Fintype O] [Fintype K]

omit [Fintype K] in
theorem eager_plan_fibers_measurable
    (kind : O → K) (children : O → List O) (fuel : Nat) (roots : List (ℝ × List O))
    (e : Equiv.Perm (O ⊕ K)) :
    MeasurableSet {x : Tape O K ℝ |
      encodePlan kind (book children fuel roots) (fun _ => none) x = e} := by
  simpa only [encodePlan_eq_tracePlan] using
    book_run_event_measurable children fuel roots
      (fun (x : Tape O K ℝ) o => x (.inl o))
      (fun o => measurable_pi_apply (Sum.inl o))
      (fun r => tracePlan kind r.1 (fun _ => none) = e)

/-- End-to-end continuous eager coupling: no abstract measurability
assumptions on the scan remain. The physical all-spokes event is provided
by interpreting the finite occurrence presentation in the genuine scan. -/
theorem continuous_eager_book_lower (μ : Measure ℝ) [SigmaFinite μ]
    (kind : O → K) (children : O → List O) (fuel : Nat) (roots : List (ℝ × List O)) :
    (Measure.pi (fun _ : O ⊕ K => μ)) {x |
        ((book children fuel roots).run (fun o => x (.inl o))).2 = true ∧
          NoConflict kind ((book children fuel roots).run (fun o => x (.inl o))).1} ≤
      (Measure.pi (fun _ : O ⊕ K => μ)) {x |
        ((book children fuel roots).run (fun o => x (.inr (kind o)))).2 = true} :=
  shared_success_lower_continuous μ kind (book children fuel roots) (fun b => b = true)
    (eager_plan_fibers_measurable kind children fuel roots)
    (book_run_event_measurable children fuel roots
      (fun (x : Tape O K ℝ) o => x (.inr (kind o)))
      (fun o => measurable_pi_apply (Sum.inr (kind o))) (fun r => r.2 = true))

end JSP960.BookSingleSurvival.Observable

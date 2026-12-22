module

public import TrueFourCycleCoreCompiler
@[expose] public section

/-! Turn exogenous branch histories into lifetimes without changing
the convention at a boundary: gating reads the state *strictly before*
its mark. Consequently the bare test is mark ≤ death. Distinct clock
coordinates may subsequently replace this by a strict test almost surely. -/
namespace JSP960.TrueFourCycle
noncomputable section

variable {K V : Type*} [DecidableEq V]

abbrev TimedSeparatedEvent (K V : Type*) := ℝ × SeparatedCoreEvent K V

def privateTimedAdvance (P : Finset V) (e : TimedSeparatedEvent K V) : Finset V :=
  match e.2 with
  | .branch _ F => privateBranchStep P F
  | .core _ => P

theorem privateTimedAdvance_subset (P : Finset V) (e : TimedSeparatedEvent K V) :
    privateTimedAdvance P e ⊆ P := by
  rcases e with ⟨t,e⟩
  cases e with
  | branch i F =>
    change (if F ⊆ P then P \ F else P) ⊆ P
    split
    · exact Finset.sdiff_subset
    · exact Finset.Subset.rfl
  | core F => exact Finset.Subset.rfl

def privateTimedBefore (P : Finset V) (ls : List (TimedSeparatedEvent K V)) (t : ℝ) : Finset V :=
  (ls.filter (fun e => decide (e.1 < t))).foldl privateTimedAdvance P

theorem privateTimedBefore_of_no_early (P : Finset V)
    (ls : List (TimedSeparatedEvent K V)) (t : ℝ)
    (h : ∀ e ∈ ls, t ≤ e.1) : privateTimedBefore P ls t = P := by
  unfold privateTimedBefore
  have hNil : ls.filter (fun e => decide (e.1 < t)) = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simp [not_lt.mpr (h e he)]
  rw [hNil]
  rfl

def privateTimedDeath (v : V) (sentinel : ℝ) :
    Finset V → List (TimedSeparatedEvent K V) → ℝ
  | _, [] => sentinel
  | P, e::tail =>
    if v ∈ privateTimedAdvance P e then privateTimedDeath v sentinel (privateTimedAdvance P e) tail
    else e.1

theorem privateTimedDeath_lower (v : V) (sentinel t : ℝ) (P : Finset V)
    (ls : List (TimedSeparatedEvent K V)) (hSentinel : t ≤ sentinel)
    (hTimes : ∀ e ∈ ls, t ≤ e.1) :
    t ≤ privateTimedDeath v sentinel P ls := by
  induction ls generalizing P with
  | nil => exact hSentinel
  | cons e tail ih =>
    unfold privateTimedDeath
    split
    · exact ih _ fun f hf => hTimes f (List.mem_cons_of_mem _ hf)
    · exact hTimes e List.mem_cons_self

theorem privateTimedBefore_mem_iff_death
    (v : V) (sentinel t : ℝ) (P : Finset V)
    (ls : List (TimedSeparatedEvent K V)) (hSentinel : t ≤ sentinel)
    (hSort : ls.Pairwise (fun a b => a.1 < b.1)) :
    v ∈ privateTimedBefore P ls t ↔ v ∈ P ∧ t ≤ privateTimedDeath v sentinel P ls := by
  induction ls generalizing P with
  | nil => simp [privateTimedBefore,privateTimedDeath,hSentinel]
  | cons e tail ih =>
    have hTail := (List.pairwise_cons.mp hSort).2
    by_cases hEarly : e.1 < t
    · have he : privateTimedBefore P (e::tail) t =
          privateTimedBefore (privateTimedAdvance P e) tail t := by
        simp [privateTimedBefore,hEarly]
      rw [he,ih (privateTimedAdvance P e) hTail]
      by_cases hV : v ∈ privateTimedAdvance P e
      · have hp := privateTimedAdvance_subset P e hV
        simp [privateTimedDeath,hV,hp]
      · simp [privateTimedDeath,hV,not_le.mpr hEarly]
    · have ht : t ≤ e.1 := le_of_not_gt hEarly
      have hAll : ∀ f ∈ e::tail, t ≤ f.1 := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact ht
        · exact ht.trans ((List.pairwise_cons.mp hSort).1 f hf).le
      rw [privateTimedBefore_of_no_early P _ _ hAll]
      simp [privateTimedDeath_lower v sentinel t P (e::tail) hSentinel hAll]

variable [Fintype K] [DecidableEq K]

def timedBareCore (root : K ↪ V) (P : Finset V) (query : List (TimedSeparatedEvent K V))
    (e : TimedSeparatedEvent K V) : Option (Finset K × Bool) :=
  match e.2 with
  | .branch _ _ => none
  | .core F => some (F,bareCoreOffer root (privateTimedBefore P query e.1) F)

theorem timed_core_compile
    (root : K ↪ V) (P : Finset V) (ls : List (TimedSeparatedEvent K V))
    (hSort : ls.Pairwise (fun a b => a.1 < b.1)) :
    compileSeparatedCore root P (ls.map Prod.snd) =
      ls.filterMap (timedBareCore root P ls) := by
  induction ls generalizing P with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨t,e⟩
    have hTail := (List.pairwise_cons.mp hSort).2
    have ht : ∀ f ∈ tail, t < f.1 := (List.pairwise_cons.mp hSort).1
    have hSame :
        tail.filterMap (timedBareCore root P ((t,e)::tail)) =
          tail.filterMap (timedBareCore root (privateTimedAdvance P (t,e)) tail) := by
      apply List.filterMap_congr rfl
      intro f hf
      have hh : privateTimedBefore P ((t,e)::tail) f.1 =
          privateTimedBefore (privateTimedAdvance P (t,e)) tail f.1 := by
        simp [privateTimedBefore,ht f hf]
      cases f with
      | mk s f =>
        cases f <;> simp_all [timedBareCore]
    cases e with
    | branch i F =>
      simp only [List.map_cons,compileSeparatedCore,List.filterMap_cons,timedBareCore]
      rw [hSame]
      exact ih _ hTail
    | core F =>
      have hP : privateTimedBefore P ((t,SeparatedCoreEvent.core F)::tail) t = P := by
        apply privateTimedBefore_of_no_early
        intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact le_rfl
        · exact (ht f hf).le
      simp only [List.map_cons,compileSeparatedCore,List.filterMap_cons,timedBareCore,
        hP]
      rw [hSame]
      exact congrArg _ (ih P hTail)

theorem timed_bare_gate_eq_lifetimes
    (root : K ↪ V) (P : Finset V) (ls : List (TimedSeparatedEvent K V))
    (t sentinel : ℝ) (F : Finset K) (hLive : ∀ i ∈ F, root i ∈ P)
    (hSentinel : t ≤ sentinel) (hSort : ls.Pairwise (fun a b => a.1 < b.1)) :
    timedBareCore root P ls (t,.core F) =
      some (F,decide (∀ i ∈ F, t ≤ privateTimedDeath (root i) sentinel P ls)) := by
  simp only [timedBareCore,Option.some.injEq,Prod.mk.injEq,true_and,bareCoreOffer]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h i hi
    exact ((privateTimedBefore_mem_iff_death (root i) sentinel t P ls hSentinel hSort).mp
      (h i hi)).2
  · intro h i hi
    exact (privateTimedBefore_mem_iff_death (root i) sentinel t P ls hSentinel hSort).mpr
      ⟨hLive i hi,h i hi⟩

end
end JSP960.TrueFourCycle

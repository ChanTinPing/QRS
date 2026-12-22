module

public import TrueFourCycleTimedStrict
public import TrueFourCycleRegisteredCompiler
@[expose] public section

/-! Precision bridge for observations at a genuine time t:
compilation of the observed prefix may consult the private schedules
of the full declared replay, but only *strictly before* each gate.
The readout is unchanged even when a core suffix has not yet appeared. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

variable {K V : Type*} [DecidableEq V]

def timedEarly (ls : List (TimedSeparatedEvent K V)) (t : ℝ) :
    List (TimedSeparatedEvent K V) :=
  ls.filter (fun e => decide (e.1 < t))

theorem privateTimedBefore_nested (P : Finset V) (ls : List (TimedSeparatedEvent K V))
    {u t : ℝ} (hu : u ≤ t) :
    privateTimedBefore P (timedEarly ls t) u = privateTimedBefore P ls u := by
  unfold privateTimedBefore timedEarly
  congr 1
  apply List.filter_filter.trans
  apply List.filter_congr
  intro e _
  by_cases h : e.1 < u
  · simp [h,h.trans_le hu]
  · simp [h]

variable [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem replay_privateLane_matches_timed_fold (root : K ↪ V)
    (ls : List (TimedSeparatedEvent K V)) (s : SeparatedCoreReplayState K V) :
    ((ls.map Prod.snd).foldl (separatedReplayStep root) s).privateLane =
      ls.foldl privateTimedAdvance s.privateLane := by
  induction ls generalizing s with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨t,e⟩
    rw [List.map_cons,List.foldl_cons,ih,List.foldl_cons]
    cases e with
    | branch i F => rfl
    | core F =>
      simp only [separatedReplayStep,separated_core_private_lane,privateTimedAdvance]

theorem compile_timed_prefix_uses_full_lane_before_marks
    (root : K ↪ V) (P : Finset V) (ls : List (TimedSeparatedEvent K V)) (t : ℝ)
    (hSort : ls.Pairwise (fun a b => a.1 < b.1)) :
    compileSeparatedCore root P ((timedEarly ls t).map Prod.snd) =
      (timedEarly ls t).filterMap (timedBareCore root P ls) := by
  have hSub : (timedEarly ls t).Sublist ls := List.filter_sublist
  rw [timed_core_compile root P _ (hSort.sublist hSub)]
  apply List.filterMap_congr rfl
  intro e he
  have ht : e.1 < t := of_decide_eq_true ((List.mem_filter.mp he).2)
  have h := privateTimedBefore_nested P ls ht.le
  rcases e with ⟨u,e⟩
  cases e <;> simp only [timedBareCore,h]

theorem separatedReplay_timed_before_boundary
    (owner : V → K) (root : K ↪ V) (hOwn : ∀ i, owner (root i) = i)
    (ls : List (TimedSeparatedEvent K V))
    (hLS : ∀ e ∈ ls, e.2.honest owner)
    (hSort : ls.Pairwise (fun a b => a.1 < b.1))
    (s : SeparatedCoreReplayState K V) (hValid : s.Valid owner root)
    (i : K) (t sentinel : ℝ) (hSentinel : t < sentinel)
    (hLive : root i ∈ s.privateLane)
    (hNoTie : ∀ S j u, (u,SeparatedCoreEvent.branch j S) ∈ ls → u ≠ t) :
    let E := timedEarly ls t
    root i ∈ effectiveCoreRun (SeparatedCoreEvent.resources root) (fun _ => true) s.actual (E.map Prod.snd) ↔
      i ∈ effectiveCoreRun Prod.fst Prod.snd (aliveCore s)
        (E.filterMap (timedBareCore root s.privateLane ls)) ∧
      t < privateTimedDeath (root i) sentinel s.privateLane ls := by
  intro E
  have hSub : E.Sublist ls := List.filter_sublist
  have hHonest : ∀ e ∈ E.map Prod.snd, e.honest owner := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact hLS f (hSub.subset hf)
  rw [separated_core_true_boundary owner root hOwn _ hHonest s hValid i,
    compile_timed_prefix_uses_full_lane_before_marks root s.privateLane ls t hSort,
    replay_privateLane_matches_timed_fold]
  change (_ ∧ root i ∈ privateTimedBefore s.privateLane ls t) ↔ _
  rw [privateTimedBefore_mem_iff_strict_death _ _ _ _ _ hSentinel hSort hLive hNoTie]

end
end JSP960.TrueFourCycle

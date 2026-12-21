module

public import TrueFourCyclePivotalAncestry
public import TrueFourCycleTimedChildSupport
@[expose] public section

/-! Every nonpivot mark on a backward alternating witness was
actually invoked in both original endpoint scans. This does not
assert that the earlier clock was merely read, nor that either
subtree transcript is an independent random object. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O C T V : Type*} [LinearOrder V]

theorem paired_path_ordinary_invoked_in_both_scans
    (children : O→List O) (kind : O→T) (pivot : T) (k : ℕ)
    (left right : O→V) (t : V) (roster path : List O)
    (h : PairedPivotPath children kind pivot k left right t roster path) :
    ∀ o∈path,kind o≠pivot →
      Event.enter o∈(scannerVisits children left k t roster).1 ∧
      Event.enter o∈(scannerVisits children right k t roster).1 := by
  induction k generalizing left right t roster path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      obtain ⟨_,_,_,hR,_,_,hEnd⟩ := h
      rcases hEnd with ⟨ha,rfl⟩|⟨_,hClock,hL,hP⟩
      · intro o ho hn
        obtain rfl := List.mem_singleton.mp ho
        exact (hn ha).elim
      · intro o ho hN
        rcases List.mem_cons.mp ho with rfl|hO
        · exact ⟨hL.subset List.mem_cons_self,hR.subset List.mem_cons_self⟩
        · obtain ⟨hRR,hLL⟩ := ih right left (right a) (children a) path hP o hO hN
          rw [←hClock] at hLL
          exact ⟨hL.subset (List.mem_cons_of_mem _ hLL),hR.subset (List.mem_cons_of_mem _ hRR)⟩

theorem timed_has_invoke_of_entered
    (get : O→V) (cat : C→List O) (next : O→C)
    (k : ℕ) (c : C) (t : V) (o : O)
    (h : Event.enter o∈(scannerVisits (cat ∘ next) get k t (cat c)).1) :
    ∃ d,Action.invoke d o∈(timed get cat next k c t).1 := by
  rw [←congrArg Prod.fst (timed_forget get cat next k c t)] at h
  obtain ⟨a,ha,hEq⟩ := List.mem_map.mp h
  cases a with
  | read d u => cases hEq
  | invoke d u =>
    have h' : u=o := Event.enter.inj hEq
    subst u
    exact ⟨d,ha⟩

end
end JSP960.TrueFourCycle

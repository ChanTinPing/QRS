module

public import TrueFourCycleNativeArbitraryAnswerHistory
public import TrueFourCycleBackwardChildDisagreement
@[expose] public section

/-! Positive side payments along an active marked path use the
actual square-cavity outcome in the correct one of its two hybrid
replicas. The result is at a common untruncated fuel, not at the
artificial true-at-zero endpoint of the recorded recursion. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O C T V : Type*} [LinearOrder V]

set_option maxHeartbeats 1500000 in
theorem paired_path_ordinary_mark_positive_at_common_fuel
    (cat : C→List O) (next : O→C) (kind : O→T) (pivot : T)
    (depth fuel : ℕ) (hfuel : depth≤fuel)
    (l r : O→V) (t : V) (c : C) (path : List O)
    (hL : ¬RawReach l cat next depth c t) (hR : ¬RawReach r cat next depth c t)
    (h : PairedPivotPath (cat∘next) kind pivot depth l r t (cat c) path) :
    ∀ o∈path,kind o≠pivot→l o=r o ∧
      ((timed l cat next fuel (next o) (l o)).2=true ∧ (timed r cat next fuel (next o) (r o)).2=false ∨
       (timed l cat next fuel (next o) (l o)).2=false ∧ (timed r cat next fuel (next o) (r o)).2=true) := by
  induction depth generalizing l r t c path with
  | zero => exact (hL trivial).elim
  | succ depth ih =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      obtain ⟨ha,hta,_,_,_,_,hRec⟩ := h
      rcases hRec with ⟨hp,rfl⟩|⟨_,hac,_,hT⟩
      · intro o ho hn
        obtain rfl := List.mem_singleton.mp ho
        exact (hn hp).elim
      · have hLocalL : ¬RawReach l cat next depth (next a) (l a) :=
          fun h' => hL ⟨a,ha,hac.trans_lt hta,h'⟩
        have hLocalR : ¬RawReach r cat next depth (next a) (r a) :=
          fun h' => hR ⟨a,ha,hta,h'⟩
        intro o ho hn
        rcases List.mem_cons.mp ho with hHead|hTail
        · subst o
          refine ⟨hac,Or.inr ?_⟩
          have A := paired_pivot_path_answers (cat∘next) kind pivot depth r l
            (r a) (cat (next a)) path hT
          have hl : (timed l cat next depth (next a) (l a)).2=false := by
            rw [hac]
            exact (congrArg Prod.snd (timed_forget l cat next depth (next a) (r a))).trans A.2
          have hr : (timed r cat next depth (next a) (r a)).2=true :=
            (congrArg Prod.snd (timed_forget r cat next depth (next a) (r a))).trans A.1
          have h1 := timed_agrees_above_raw_bound l cat next depth fuel depth (next a) (l a)
            (Nat.le_of_succ_le hfuel) le_rfl hLocalL
          have h2 := timed_agrees_above_raw_bound r cat next depth fuel depth (next a) (r a)
            (Nat.le_of_succ_le hfuel) le_rfl hLocalR
          rw [h1,h2,hl,hr]
          exact ⟨rfl,rfl⟩
        · have h' := ih (Nat.le_of_succ_le hfuel) r l (r a) (next a) path hLocalR
            (hac ▸ hLocalL) hT o hTail hn
          exact ⟨h'.1.symm,h'.2.elim (fun h=>.inr ⟨h.2,h.1⟩) (fun h=>.inl ⟨h.2,h.1⟩)⟩

end
end JSP960.TrueFourCycle


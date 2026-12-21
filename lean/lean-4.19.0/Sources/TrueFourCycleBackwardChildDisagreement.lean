module

public import TrueFourCycleBackwardTraceMarks
@[expose] public section

/-! The selected common mark's two child calls genuinely disagree at
their original physical threshold. No statement about extra edges
comes from Boolean discrepancy alone; the paired path also keeps
the two actual full invoke records. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O C T V : Type*} [LinearOrder V]

theorem paired_pivot_path_answers
    (children : O→List O) (kind : O→T) (pivot : T) (k : ℕ)
    (l r : O→V) (t : V) (roster path : List O)
    (h : PairedPivotPath children kind pivot k l r t roster path) :
    (scannerVisits children l k t roster).2=true ∧
    (scannerVisits children r k t roster).2=false := by
  cases k with
  | zero => exact h.elim
  | succ k =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      obtain ⟨ha,ht,hWin,_,_,hLose,_⟩ := h
      have hor (get : O→V) (n : ℕ) (t : V) (ls : List O) :
          (scannerVisits children get n t ls).2=((Eager.scanner children n t ls).run get).2 :=
        congrArg Prod.snd (scannerVisits_replays children get n t ls)
      constructor
      · rw [hor,scanner_succ_survives_iff]
        intro o ho hlt
        rw [←hor]
        exact hLose o ho hlt
      · cases hm : (scannerVisits children r (k+1) t roster).2
        · rfl
        · rw [hor,scanner_succ_survives_iff] at hm
          have hFalse := hm a ha ht
          rw [←hor,hWin] at hFalse
          exact False.elim (Bool.false_ne_true hFalse.symm)

set_option maxHeartbeats 950000 in
theorem paired_path_ordinary_children_disagree_common_fuel
    (cat : C→List O) (next : O→C) (kind : O→T) (pivot : T)
    (depth fuel : ℕ) (hfuel : depth≤fuel)
    (l r : O→V) (t : V) (c : C) (path : List O)
    (hL : ¬RawReach l cat next depth c t)
    (hR : ¬RawReach r cat next depth c t)
    (h : PairedPivotPath (cat ∘ next) kind pivot depth l r t (cat c) path) :
    ∀ o∈path,kind o≠pivot →
      l o=r o ∧ (timed l cat next fuel (next o) (l o)).2≠
        (timed r cat next fuel (next o) (r o)).2 := by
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
        intro o ho _hn
        rcases List.mem_cons.mp ho with hA|hA
        · subst o
          refine ⟨hac,?_⟩
          have A := paired_pivot_path_answers (cat ∘ next) kind pivot depth r l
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
          exact Bool.false_ne_true
        · have h' := ih (Nat.le_of_succ_le hfuel) r l (r a) (next a) path hLocalR
            (hac ▸ hLocalL) hT o hA _hn
          exact ⟨h'.1.symm,h'.2.symm⟩

end
end JSP960.TrueFourCycle

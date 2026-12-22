module

public import TrueFourCycleForwardFromBackward
public import BookJointSurvivalCommonFuel
@[expose] public section

/-! A genuinely invoked child is a full contiguous body of its
enclosing timed scan. Under the raw-depth guard it can be re-run with
common fuel without changing anything, so support from the two local
successes remains a subset of the actual fixed terminal-root tapes. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.InvocationProgram
noncomputable section
variable {O C V : Type*} [LinearOrder V]

theorem timedBatch_recorded_invoke_is_direct_or_child
    (run : O→V→List (Action C O)×Bool) (c : C) (t : V) (ls : List (O×V))
    (d : C) (o : O) (h : Action.invoke d o∈(timedBatch run c t ls).1) :
    (d=c ∧ ∃ v,(o,v)∈ls ∧ v<t ∧
      (run o v).1⊆(timedBatch run c t ls).1) ∨
    (∃ p∈ls,p.2<t ∧ Action.invoke d o∈(run p.1 p.2).1 ∧
      (run p.1 p.2).1⊆(timedBatch run c t ls).1) := by
  induction ls with
  | nil => simp [timedBatch] at h
  | cons q ls ih =>
    obtain ⟨a,v⟩ := q
    by_cases hv : v<t
    · have hBody : (run a v).1⊆(timedBatch run c t ((a,v)::ls)).1 := by
        intro z hz
        cases hPass : (run a v).2
        · simp only [timedBatch,hv,ite_eq_left,hPass,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inl hz)
        · simp only [timedBatch,hv,ite_eq_left,hPass,List.mem_cons]
          exact Or.inr hz
      have had :
        Action.invoke d o=Action.invoke c a ∨ Action.invoke d o∈(run a v).1 ∨
          Action.invoke d o∈(timedBatch run c t ls).1 ∧ (run a v).2=false := by
        cases hPass : (run a v).2
        · simp only [timedBatch,hv,ite_eq_left,hPass,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append] at h
          simpa [hPass] using h
        · simp only [timedBatch,hv,ite_eq_left,hPass,List.mem_cons] at h
          exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
      rcases had with he|hC|⟨hT,hRun⟩
      · obtain ⟨rfl,rfl⟩ := Action.invoke.inj he
        exact Or.inl ⟨rfl,v,List.mem_cons_self,hv,hBody⟩
      · exact Or.inr ⟨(a,v),List.mem_cons_self,hv,hC,hBody⟩
      · have hTail : (timedBatch run c t ls).1⊆(timedBatch run c t ((a,v)::ls)).1 := by
          intro z hz
          simp only [timedBatch,hv,ite_eq_left,hRun,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append]
          exact Or.inr (Or.inr hz)
        rcases ih hT with ⟨rfl,v,hV,hvt,hS⟩|⟨p,hV,hvt,hM,hS⟩
        · exact Or.inl ⟨rfl,v,List.mem_cons_of_mem _ hV,hvt,hS.trans hTail⟩
        · exact Or.inr ⟨p,List.mem_cons_of_mem _ hV,hvt,hM,hS.trans hTail⟩
    · have hEq : timedBatch run c t ((a,v)::ls)=timedBatch run c t ls := by simp [timedBatch,hv]
      rw [hEq] at h ⊢
      rcases ih h with ⟨rfl,v,hV,hvt,hS⟩|⟨p,hV,hvt,hM,hS⟩
      · exact Or.inl ⟨rfl,v,List.mem_cons_of_mem _ hV,hvt,hS⟩
      · exact Or.inr ⟨p,List.mem_cons_of_mem _ hV,hvt,hM,hS⟩

theorem rawReach_succ_implies_previous
    (get : O→V) (cat : C→List O) (next : O→C) (k : ℕ) (c : C) (t : V)
    (h : RawReach get cat next (k+1) c t) : RawReach get cat next k c t := by
  induction k generalizing c t with
  | zero => trivial
  | succ k ih =>
    obtain ⟨a,ha,hA,hChild⟩ := h
    exact ⟨a,ha,hA,ih (next a) (get a) hChild⟩

set_option maxHeartbeats 950000 in
theorem timed_actual_invoked_child_common_fuel_support
    (get : O→V) (cat : C→List O) (next : O→C) (k : ℕ) (c : C) (t : V)
    (hRaw : ¬RawReach get cat next k c t) (d : C) (o : O)
    (h : Action.invoke d o∈(timed get cat next k c t).1) :
    ¬RawReach get cat next k (next o) (get o) ∧
    (timed get cat next k (next o) (get o)).1⊆(timed get cat next k c t).1 := by
  induction k generalizing c t with
  | zero => exact (hRaw trivial).elim
  | succ k ih =>
    let run := fun a v => timed get cat next k (next a) v
    let ls := ordered get (cat c)
    have hSub : (timedBatch run c t ls).1⊆(timed get cat next (k+1) c t).1 :=
      fun _ hz => List.mem_append_right _ hz
    have hIn : Action.invoke d o∈(timedBatch run c t ls).1 := by
      change Action.invoke d o∈(cat c).map (Action.read c)++(timedBatch run c t ls).1 at h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨a,_,he⟩ := List.mem_map.mp h
        cases he
      · exact h
    have hNo (p : O×V) (hp : p∈ls) (ht : p.2<t) : ¬RawReach get cat next k (next p.1) p.2 := by
      intro he
      have hV := ordered_mem_value get (cat c) p hp
      exact hRaw ⟨p.1,fst_mem_of_ordered hp,hV ▸ ht,hV ▸ he⟩
    rcases timedBatch_recorded_invoke_is_direct_or_child run c t ls d o hIn with
      ⟨_,v,hv,hvt,hs⟩|⟨p,hp,hpt,hI,hC⟩
    · have hV : v=get o := ordered_mem_value get (cat c) (o,v) hv
      subst v
      have hChild := hNo (o,get o) hv hvt
      have hStable := timed_agrees_above_raw_bound get cat next k (k+1) k (next o) (get o)
        (Nat.le_succ _) le_rfl hChild
      refine ⟨?_,?_⟩
      · intro H
        exact hChild (rawReach_succ_implies_previous get cat next k _ _ H)
      · rw [hStable]
        exact hs.trans hSub
    · obtain ⟨hLoc,hChild⟩ := ih (next p.1) p.2 (hNo p hp hpt) hI
      have hStable := timed_agrees_above_raw_bound get cat next k (k+1) k (next o) (get o)
        (Nat.le_succ _) le_rfl hLoc
      refine ⟨?_,?_⟩
      · intro H
        exact hLoc (rawReach_succ_implies_previous get cat next k _ _ H)
      · rw [hStable]
        exact hChild.trans (hC.trans hSub)

end
end JSP960.TrueFourCycle

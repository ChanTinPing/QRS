module

public import BookJointSurvivalEarlierBlock
public import BookJointSurvivalReset
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram

section
variable {C O V : Type*} [LinearOrder V]

/-- Each reached call first tests whether any of its focus has already been forcibly deleted.
    The row catalogue and clocks remain the exterior-only ones, not the joint ON catalogue. -/
def restoreForcedTimed (ok : C→V→Bool) (get : O→V) (catalog : C→List O) (next : O→C) :
    ℕ → C → V → List (Action C O) × Bool
  | j,c,t =>
    if ok c t then
      match j with
      | 0 => ([],true)
      | k+1 =>
        let more := timedBatch (fun o v => restoreForcedTimed ok get catalog next k (next o) v)
          c t (ordered get (catalog c))
        ((catalog c).map (Action.read c) ++ more.1, more.2)
    else ([],false)

theorem restore_timedBatch_replay_invoked
    (F G : O→V→List (Action C O) × Bool) (c : C) (t : V) (L : List (O×V))
    (h : ∀ p ∈ L, Action.invoke c p.1 ∈ (timedBatch F c t L).1 → G p.1 p.2 = F p.1 p.2) :
    timedBatch G c t L = timedBatch F c t L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨o,v⟩
    by_cases hv : v<t
    · have hHead : Action.invoke c o ∈ (timedBatch F c t ((o,v)::L)).1 := by
        cases hb : (F o v).2 <;> simp [timedBatch,hv,hb]
      have hEq : G o v = F o v := h (o,v) List.mem_cons_self hHead
      cases hb : (F o v).2
      · have hTail : timedBatch G c t L = timedBatch F c t L := ih (by
          intro p hp hp'
          exact h p (List.mem_cons_of_mem _ hp) (by
            simp only [timedBatch,ite_eq_left hv,hb,Bool.false_eq_true,ite_false]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ hp')))
        simp only [timedBatch,ite_eq_left hv,hEq,hb,Bool.false_eq_true,ite_false,hTail]
      · simp only [timedBatch,ite_eq_left hv,hEq,hb,ite_true]
    · have hTail : timedBatch G c t L = timedBatch F c t L := ih (by
        intro p hp hp'
        apply h p (List.mem_cons_of_mem _ hp)
        simpa only [timedBatch,ite_eq_right hv] using hp')
      simp only [timedBatch,ite_eq_right hv,hTail]

/-- If the additional focus test is true on every call actually entered by the OFF tape,
    replaying it with that test changes neither the trace nor the bit. No assumption on skipped
    calls (and hence no conditioning on the full candidate tree) is used. -/
theorem restore_forced_timed_eq_of_safe_trace
    (ok : C→V→Bool) (get : O→V) (catalog : C→List O) (next : O→C)
    (j : ℕ) (c : C) (t : V) (hRoot : ok c t=true)
    (hSafe : ∀ p o, Action.invoke p o ∈ (timed get catalog next j c t).1 →
      ok (next o) (get o)=true) :
    restoreForcedTimed ok get catalog next j c t = timed get catalog next j c t := by
  induction j generalizing c t with
  | zero => simp only [restoreForcedTimed,hRoot,ite_true,timed]
  | succ j ih =>
    let F (o : O) (v : V) := timed get catalog next j (next o) v
    let G (o : O) (v : V) := restoreForcedTimed ok get catalog next j (next o) v
    let L := ordered get (catalog c)
    have hC (p : O×V) (hp : p∈L) : p.2=get p.1 := ordered_mem_value get _ _ hp
    have hSS : ∀ p o, Action.invoke p o ∈ (timedBatch F c t L).1 →
        ok (next o) (get o)=true := by
      intro p o ha
      apply hSafe p o
      change Action.invoke p o ∈ (catalog c).map (Action.read c) ++ (timedBatch F c t L).1
      exact List.mem_append_right _ ha
    have hBatch (K : List (O×V)) (hCK : ∀ p ∈ K,p.2=get p.1)
        (hSK : ∀ p o,Action.invoke p o ∈ (timedBatch F c t K).1 →
          ok (next o) (get o)=true) : timedBatch G c t K=timedBatch F c t K := by
      induction K with
      | nil => rfl
      | cons pr K ihK =>
        obtain ⟨o,v⟩ := pr
        have hClock : v=get o := hCK (o,v) List.mem_cons_self
        have hK (p : O×V) (hp : p∈K) := hCK p (List.mem_cons_of_mem _ hp)
        by_cases hv : v<t
        · have hOwn : Action.invoke c o ∈ (timedBatch F c t ((o,v)::K)).1 := by
            cases hb : (F o v).2 <;> simp [timedBatch,hv,hb]
          have hRoot' : ok (next o) v=true := by simpa only [hClock] using hSK c o hOwn
          have hChild (p : C) (x : O) (hx : Action.invoke p x∈(F o v).1) :
              ok (next x) (get x)=true := by
            apply hSK p x
            cases hb : (F o v).2
            · simp only [timedBatch,ite_eq_left hv,hb,Bool.false_eq_true,ite_false]
              exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
            · simp only [timedBatch,ite_eq_left hv,hb,ite_true]
              exact List.mem_cons_of_mem _ hx
          have hEq : G o v=F o v := ih (next o) v hRoot' hChild
          cases hb : (F o v).2
          · have hTail : timedBatch G c t K=timedBatch F c t K := ihK hK (by
              intro p x hx
              apply hSK p x
              simp only [timedBatch,ite_eq_left hv,hb,Bool.false_eq_true,ite_false]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ hx))
            simp only [timedBatch,ite_eq_left hv,hEq,hb,Bool.false_eq_true,ite_false,hTail]
          · simp only [timedBatch,ite_eq_left hv,hEq,hb,ite_true]
        · have hTail : timedBatch G c t K=timedBatch F c t K := ihK hK (by
            intro p x hx
            apply hSK p x
            simpa only [timedBatch,ite_eq_right hv] using hx)
          simp only [timedBatch,ite_eq_right hv,hTail]
    unfold restoreForcedTimed
    rw [ite_eq_left hRoot]
    change ((catalog c).map (Action.read c) ++ (timedBatch G c t L).1,(timedBatch G c t L).2) =
      ((catalog c).map (Action.read c) ++ (timedBatch F c t L).1,(timedBatch F c t L).2)
    rw [hBatch L hC hSS]

theorem restore_forced_timed_at_lower_horizon
    (ok : C→V→Bool) (get : O→V) (catalog : C→List O) (next : O→C)
    (j : ℕ) (c : C) (s t : V) (hst : s≤t) (hRoot : ok c s=true)
    (hSafe : ∀ p o, Action.invoke p o ∈ (timed get catalog next j c t).1 →
      ok (next o) (get o)=true) :
    restoreForcedTimed ok get catalog next j c s = timed get catalog next j c s := by
  refine restore_forced_timed_eq_of_safe_trace ok get catalog next j c s hRoot ?_
  obtain ⟨L,hL⟩ := timed_lower_prefix get catalog next j c s t hst
  intro p o hpo
  exact hSafe p o (by rw [←hL]; exact List.mem_append_left _ hpo)

end
end JSP960.TrueFourCycle

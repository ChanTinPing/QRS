module

public import TrueFourCycleHigherOffPaletteIsolation
public import TrueFourCycleMixedBraceChronology
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

/-- The invariant follows *actual invocation marks*. An eager read
which never invokes a child inherits its caller's color without
inventing a new causal edge. -/
theorem higher_off_causal_palette_reads {O C : Type*}
    (next : O→C) (OK : C→Prop)
    {s : Ready C O} {xs : List (Action C O)}
    (hCaus : Causal next s xs)
    (hCall : ∀ c∈s.1,OK c) (hRead : ∀ p∈s.2,OK p.1)
    (hStep : ∀ c o,Action.invoke c o∈xs → OK c → OK (next o)) :
    ∀ c o, Action.read c o∈xs → OK c := by
  induction hCaus with
  | nil _ => simp
  | @cons s act rest hReady hRest ih =>
    have hTail (c o) (h : Action.invoke c o∈rest) (hOk : OK c) :=
      hStep c o (List.mem_cons_of_mem _ h) hOk
    cases act with
    | read c o =>
      have hNow : OK c := hCall c hReady
      have hC' : ∀ x∈(remember next s (.read c o)).1,OK x := hCall
      have hR' : ∀ p∈(remember next s (.read c o)).2,OK p.1 := by
        intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl|hh
        · exact hNow
        · exact hRead _ hh
      intro d q h
      rcases List.mem_cons.mp h with hh|hh
      · have hd : d=c := (Action.read.inj hh).1
        exact hd.symm ▸ hNow
      · exact ih hC' hR' hTail d q hh
    | invoke c o =>
      have hNow : OK c := hRead (c,o) hReady
      have hNext : OK (next o) := hStep c o List.mem_cons_self hNow
      have hC' : ∀ x∈(remember next s (.invoke c o)).1,OK x := by
        intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl|hh
        · exact hNext
        · exact hCall _ hh
      have hR' : ∀ p∈(remember next s (.invoke c o)).2,OK p.1 := hRead
      intro d q h
      rcases List.mem_cons.mp h with hh|hh
      · cases hh
      · exact ih hC' hR' hTail d q hh

theorem higher_off_single_timed_reads_have_root_palette {O C K : Type*}
    (get : O→ℝ) (cat : C→List O) (next : O→C) (k : ℕ) (root : C) (t : ℝ)
    (rootColour : K) (B : Set K) (colour : C→K)
    (hRoot : colour root=rootColour)
    (hInvoke : ∀ c o,Action.invoke c o∈(timed get cat next k root t).1 →
      higherPaletteStep B (colour c) (colour (next o))) :
    ∀ c o,Action.read c o∈(timed get cat next k root t).1 →
      higherPaletteStep B rootColour (colour c) := by
  apply higher_off_causal_palette_reads next (fun c=>higherPaletteStep B rootColour (colour c))
    (timed_causal get cat next k root t ({root},∅) (Set.mem_singleton _))
  · intro c hc
    have he : c=root := Set.mem_singleton_iff.mp hc
    rw [he,hRoot]
    exact Or.inl rfl
  · simp
  · intro c o ho hc
    exact higher_palette_step_trans B hc (hInvoke c o ho)

#print axioms higher_off_single_timed_reads_have_root_palette
end
end JSP960.TrueFourCycle

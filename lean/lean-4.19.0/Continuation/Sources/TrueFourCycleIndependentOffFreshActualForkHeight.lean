module

public import TrueFourCycleIndependentOffFreshActualFormalBirthSteps
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_actual_formal_steps_live
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) :
    ∀ q∈offFreshActualFormalSteps S hs e he, q.1∈S.roster ∧ q.2∈S.graph := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases h : e=(0,1)
    · subst e
      simp [offFreshActualFormalSteps]
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
      intro q hq
      rw [offFreshActualFormalSteps,dite_eq_right h,List.mem_append] at hq
      rcases hq with hq|hq
      · exact ih p.2 (hp.2.trans_le hk.le) p hp.1 rfl q hq
      · have hEq : q=(t,e) := by simpa only [List.mem_singleton] using hq
        rw [hEq]
        exact ⟨ht.1,he⟩

theorem off_fresh_actual_formal_end_height
    (e : Edge) (L : List (Offer×Edge)) (h : offFreshFormalBirthPath e L) :
    (offFreshFormalEnd e L).2=((L.map (fun q=>q.1.c)).getLast?).getD e.2 := by
  induction L generalizing e with
  | nil => rfl
  | cons o L ih =>
    obtain ⟨t,g⟩ := o
    have hChild : degreeGateBirthChild t g := h.2.1
    have hTail : offFreshFormalBirthPath g L := h.2.2
    change (offFreshFormalEnd g L).2=((t.c::L.map (fun q=>q.1.c)).getLast?).getD e.2
    rw [ih g hTail,degree_gate_child_top t g hChild]
    cases L with
    | nil => rfl
    | cons o L => simp [List.getLast?]

theorem off_fresh_formal_end_in_graph
    (S : DegreeGateCoverChart) (e : Edge) (he : e∈S.graph)
    (L : List (Offer×Edge)) (hL : ∀ q∈L,q.2∈S.graph) :
    offFreshFormalEnd e L∈S.graph := by
  induction L generalizing e with
  | nil => exact he
  | cons q L ih =>
    obtain ⟨t,g⟩ := q
    exact ih g (hL (t,g) List.mem_cons_self) (fun q hq => hL q (List.mem_cons_of_mem _ hq))

#print axioms off_fresh_actual_formal_steps_live
#print axioms off_fresh_actual_formal_end_height
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

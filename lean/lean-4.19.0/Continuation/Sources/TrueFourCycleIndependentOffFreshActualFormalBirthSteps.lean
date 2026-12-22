module

public import TrueFourCycleIndependentOffFreshSharedAnchorBeforeFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_fresh_formal_end_append (e : Edge) (L R : List (Offer×Edge)) :
    offFreshFormalEnd e (L++R) = offFreshFormalEnd (offFreshFormalEnd e L) R := by
  induction L generalizing e with
  | nil => rfl
  | cons o L ih => cases o; exact ih _

theorem off_fresh_formal_birth_path_append (e : Edge) (L R : List (Offer×Edge)) :
    offFreshFormalBirthPath e (L++R) ↔
      offFreshFormalBirthPath e L ∧ offFreshFormalBirthPath (offFreshFormalEnd e L) R := by
  induction L generalizing e with
  | nil => simp [offFreshFormalBirthPath,offFreshFormalEnd]
  | cons o L ih =>
    obtain ⟨t,g⟩ := o
    simp only [List.cons_append,offFreshFormalBirthPath,offFreshFormalEnd,ih]
    tauto

def offFreshActualFormalSteps (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) : List (Offer×Edge) :=
  if h : e=(0,1) then [] else
    let t := degreeGateBirthOf hs e he h
    let ht := degree_gate_birth_of_spec hs e he h
    let hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
    offFreshActualFormalSteps S hs (degreeGateBirthParent t) hp.1++[(t,e)]
termination_by e.2
decreasing_by exact hp.2

/-- Literal actual birth path, recording the child followed at
each ancestor. The two lists can agree in first projections and
still have different final spokes at the fork. -/
theorem off_fresh_actual_formal_steps_spec
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) :
    let steps := offFreshActualFormalSteps S hs e he
    steps.map Prod.fst=degreeGateAncestralBirths S hs e he ∧
    offFreshFormalEnd (0,1) steps=e ∧ offFreshFormalBirthPath (0,1) steps := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases h : e=(0,1)
    · subst e
      simp [offFreshActualFormalSteps,degreeGateAncestralBirths,offFreshFormalEnd,offFreshFormalBirthPath]
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
      obtain ⟨hM,hE,hP⟩ := ih p.2 (hp.2.trans_le hk.le) p hp.1 rfl
      rw [offFreshActualFormalSteps,dite_eq_right h,degreeGateAncestralBirths,dite_eq_right h]
      refine ⟨?_,?_,?_⟩
      · rw [List.map_append,hM]
        rfl
      · rw [off_fresh_formal_end_append,hE]
        rfl
      · rw [off_fresh_formal_birth_path_append,hE]
        exact ⟨hP,rfl,ht.2,trivial⟩

#print axioms off_fresh_actual_formal_steps_spec
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

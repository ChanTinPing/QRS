module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanRelabel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

abbrev DegreeGateForkPlanCode (k l r : ℕ) := (Fin (k+l+r) → Bool) × Bool

/-- Only the entrance to the right arm can switch to the other child
of a shared positive occurrence. All addresses are ordinary chronological
slot indices in the trunk–left–right enumeration. -/
def degreeGateForkPlan (k l r : ℕ) (B : DegreeGateForkPlanCode k l r) (i : ℕ) :
    Option (ℕ×Bool) :=
  if h : i<k+l+r then
    if i=k+l then
      if k=0 then none else some (k-1,B.2)
    else if i=0 then none else some (i-1,B.1 ⟨i-1,by omega⟩)
  else none

theorem degree_gate_fork_plan_code_count (k l r : ℕ) :
    Fintype.card (DegreeGateForkPlanCode k l r) = 2^(k+l+r)*2 := by
  simp

theorem degree_gate_fork_plan_chronological (k l r : ℕ)
    (B : DegreeGateForkPlanCode k l r) (i j : ℕ) (b : Bool) :
    degreeGateForkPlan k l r B i=some (j,b) → j < i := by
  unfold degreeGateForkPlan
  split_ifs with h hi hk h₀
  · intro h
    cases h
  · intro h
    have hj := congrArg Prod.fst (Option.some.inj h)
    omega
  · intro h
    cases h
  · intro h
    have hj := congrArg Prod.fst (Option.some.inj h)
    omega
  · intro h
    cases h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

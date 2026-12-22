module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostInnovationsWalk
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDriftTimeCauchy
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Additive stopped cost equals the sum of genuine guarded prefix
expectations.  No independence between two prefix times is used. -/
theorem degree_gate_walk_cost_is_sum_of_prefix_means (T : Finset Offer)
    (active : ℕ→Graph→Prop) (a : ℕ→Graph→ℝ) (n i : ℕ) (G : Graph) :
    degreeGateBracketTotal T active a n i G=
      ∑ j∈range n,guardedHostMean T (fun l g=>active l g ∧ (liveProposals T g).Nonempty)
        (a (i+j)) j i G := by
  induction n generalizing i G with
  | zero=>simp [degreeGateBracketTotal]
  | succ n ih =>
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · rw [degreeGateBracketTotal,ite_eq_left h,sum_range_succ']
      simp only [Nat.add_zero,guardedHostMean,ite_eq_left h]
      simp only [ih]
      simp only [←sum_div]
      rw [sum_comm]
      have hShift (j : ℕ) : i+1+j=i+(j+1) := by omega
      simp only [hShift]
      ring
    · rw [degreeGateBracketTotal,ite_eq_right h]
      symm
      exact sum_eq_zero (fun j _=>by cases j <;> simp [guardedHostMean,h])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

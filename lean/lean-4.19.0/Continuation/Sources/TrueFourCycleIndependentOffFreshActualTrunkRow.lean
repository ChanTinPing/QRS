module

public import TrueFourCycleIndependentOffFreshTrunkRelativeRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The two actual remaining spokes of one live native candidate.
This pays the branching factor two directly by removing the known
parent from its three genuine physical edges. -/
theorem off_fresh_native_two_children_card (e : Edge) (τ : Offer) (h : e∈τ.edges) :
    (degreeGateFirstChildren e τ).card=2 := by
  change (τ.edges.toFinset.erase e).card=2
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr h),degree_gate_offer_card]

/-- Relative forward trunk row after excluding all old labels.
Only the regular trunk levels branch twice; the final shared
candidate roster is not doubled before entrance-port selection. -/
theorem off_fresh_actual_trunk_branch_row
    (T : Finset Offer) (a x : ℕ) (F : Finset ℕ) (h ε δ : ℝ)
    (hTrack : |((offFreshIncidentOffers T a x).card:ℝ)-h|≤ε*h)
    (hBudget : (F.card:ℝ)≤δ*h) :
    let R := offFreshActualTipOffers T a x F
    let e := JSP960.RemovalTerminalLaw.canonicalEdge a x
    ((∑ τ∈R,((degreeGateFirstChildren e τ).card:ℝ)) =
      2*(R.card:ℝ)) ∧
    |(∑ τ∈R,((degreeGateFirstChildren e τ).card:ℝ))-2*h|≤(ε+δ)*(2*h) := by
  intro R e
  have hLocal (τ : Offer) (hτ : τ∈R) : ((degreeGateFirstChildren e τ).card:ℝ)=2 := by
    have hi : e∈τ.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
    exact_mod_cast (off_fresh_native_two_children_card e τ hi)
  have hC : (∑ τ∈R,((degreeGateFirstChildren e τ).card:ℝ))=2*(R.card:ℝ) := by
    rw [Finset.sum_congr rfl hLocal]
    simp [nsmul_eq_mul,mul_comm]
  refine ⟨hC,?_⟩
  rw [hC,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have H := mul_le_mul_of_nonneg_left (off_fresh_actual_tip_relative_of_row T a x F h ε δ hTrack hBudget)
    (by norm_num : (0:ℝ)≤2)
  nlinarith only [H]

#print axioms off_fresh_actual_trunk_branch_row
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

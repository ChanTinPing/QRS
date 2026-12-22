module

public import TerminalEdgeMassNativePrefixWeightedDenomLeading
public import TerminalEdgeMassNativePrefixSignedRowMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_paid_hit_atom_norm (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (d : ℝ)
    (hRow : ∀ e∈G.toFinset,degreeGateIncDegree T e≤d) :
    (∑ q∈T,∑ f∈q.edges.toFinset,∑ τ∈T,
      (if degreeGateAttenuated f q τ then (1:ℝ) else 0)^2)≤6*d*(T.card:ℝ) := by
  have hI (e : Edge) :
      degreeGateIncDegree T e =∑ τ∈T,degreeGateIncWeight τ e := by
    unfold degreeGateIncDegree degreeGateIncWeight
    rw [←sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hNorm (q : Offer) (hq : q∈T) :
      (∑ f∈q.edges.toFinset,∑ τ∈T,
        (if degreeGateAttenuated f q τ then (1:ℝ) else 0)^2)≤6*d := by
    have heq (f : Edge) (τ : Offer) :
        (if degreeGateAttenuated f q τ then (1:ℝ) else 0)^2=
          if degreeGateAttenuated f q τ then (1:ℝ) else 0 := by split_ifs <;> norm_num
    simp_rw [heq]
    rw [sum_comm]
    simp_rw [degree_gate_sum_paid_gate_atoms]
    have hV (τ : Offer) :
        (if degreeGateDistinctOverlap q τ then (1:ℝ) else 0)≤
          ∑ e∈q.edges.toFinset,degreeGateIncWeight τ e := by
      by_cases hh : degreeGateDistinctOverlap q τ
      · obtain ⟨hne,e,he,hτ⟩ := hh
        rw [ite_eq_left (show degreeGateDistinctOverlap q τ from ⟨hne,e,he,hτ⟩),←show degreeGateIncWeight τ e=1 by simp [degreeGateIncWeight,hτ]]
        exact single_le_sum (f:=degreeGateIncWeight τ)
          (fun e _=>by unfold degreeGateIncWeight; split_ifs <;> norm_num) (List.mem_toFinset.mpr he)
      · rw [ite_eq_right hh]
        exact sum_nonneg (fun e _=>by unfold degreeGateIncWeight; split_ifs <;> norm_num)
    have hM : (∑ e∈q.edges.toFinset,degreeGateIncDegree T e)≤3*d := by
      calc
        _ ≤ ∑ _∈q.edges.toFinset,d := by
          refine sum_le_sum fun e he=>hRow e ?_
          exact List.mem_toFinset.mpr (eligible_iff_edges.mp (hT q hq) e (List.mem_toFinset.mp he))
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]; norm_num
    calc
      _ ≤ ∑ τ∈T,2*(∑ e∈q.edges.toFinset,degreeGateIncWeight τ e) :=
        sum_le_sum (fun τ _=>mul_le_mul_of_nonneg_left (hV τ) (by norm_num))
      _ = 2*(∑ e∈q.edges.toFinset,degreeGateIncDegree T e) := by
        rw [←mul_sum,sum_comm]; simp only [hI]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hM (by norm_num)).trans_eq (by ring)
  exact (sum_le_sum hNorm).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; ring)

#print axioms degree_gate_paid_hit_atom_norm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

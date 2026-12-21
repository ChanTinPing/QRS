module

public import TerminalEdgeMassNativePrefixWeightedLinearize
public import TerminalEdgeMassNativePrefixFrobeniusSchur
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_child_occurrence_frobenius {ι : Type*} (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (U : Finset ι) (F : Edge→ι→ℝ) (d : ℝ)
    (hRow : ∀ e∈G.toFinset,degreeGateIncDegree T e≤d) :
    (∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈U,(∑ f∈q.edges.toFinset.erase e,F f τ)^2)≤
      9*d*(∑ e∈G.toFinset,∑ τ∈U,(F e τ)^2) := by
  classical
  have hOne (q : Offer) (e : Edge) (τ : ι) :
      (∑ f∈q.edges.toFinset.erase e,F f τ)^2≤3*(∑ f∈q.edges.toFinset,(F f τ)^2) := by
    have H := sum_mul_sq_le_sq_mul_sq (q.edges.toFinset.erase e) (fun _=>(1:ℝ)) (fun f=>F f τ)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H
    refine H.trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _=>sq_nonneg _) (by norm_num))
    · exact_mod_cast (show (q.edges.toFinset.erase e).card≤3 from
        (card_le_card (erase_subset _ _)).trans (by rw [degree_gate_offer_card]))
    · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>sq_nonneg _)
  calc
    _ ≤ ∑ q∈T,∑ e∈q.edges.toFinset,∑ τ∈U,3*(∑ f∈q.edges.toFinset,(F f τ)^2) :=
      sum_le_sum (fun q _=>sum_le_sum (fun e _=>sum_le_sum (fun τ _=>hOne q e τ)))
    _ = 9*(∑ q∈T,∑ f∈q.edges.toFinset,∑ τ∈U,(F f τ)^2) := by
      simp only [←mul_sum,Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]
      have hX (q : Offer) : (∑ τ∈U,∑ f∈q.edges.toFinset,(F f τ)^2)=
          ∑ f∈q.edges.toFinset,∑ τ∈U,(F f τ)^2 := sum_comm
      simp only [hX,←mul_sum]
      push_cast
      ring
    _ ≤ _ := by
      rw [degree_gate_face_incidence_exchange _ _ hT, mul_assoc]
      conv_rhs => arg 2; rw [mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun e he=>
        mul_le_mul_of_nonneg_right (hRow e he) (sum_nonneg fun _ _=>sq_nonneg _))) (by norm_num)

#print axioms degree_gate_child_occurrence_frobenius
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

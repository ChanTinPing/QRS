module

public import TerminalEdgeMassNativePrefixWeightedTotal
public import TerminalEdgeMassNativePrefixSignedRowMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_face_incidence_exchange (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (f : Edge→ℝ) :
    (∑ q∈T,∑ e∈q.edges.toFinset,f e)=
      ∑ e∈G.toFinset,degreeGateIncDegree T e*f e := by
  classical
  have H₁ (q : Offer) (hq : q∈T) : (∑ e∈q.edges.toFinset,f e)=
      ∑ e∈G.toFinset,if e∈q.edges then f e else 0 := by
    rw [←sum_filter]
    apply sum_congr _ (fun _ _=>rfl)
    ext e
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨fun he=>⟨eligible_iff_edges.mp (hT q hq) e he,he⟩,And.right⟩
  rw [sum_congr rfl H₁,sum_comm]
  apply sum_congr rfl
  intro e _
  rw [←sum_filter,Finset.sum_const]
  unfold degreeGateIncDegree
  rw [nsmul_eq_mul]

theorem degree_gate_weighted_adj_linearize (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h : ℝ) (u : Offer→ℝ) (v : Edge→ℝ) :
    (∑ e∈G.toFinset,∑ f∈G.toFinset,degreeGateWeightedAdj T h (fun q=>1+u q) (fun e=>1+v e) e f)=
      (2/h)*(3*(T.card:ℝ)+3*(∑ q∈T,u q)+
        (∑ e∈G.toFinset,degreeGateIncDegree T e*v e)+
        (∑ q∈T,u q*(∑ e∈q.edges.toFinset,v e))) := by
  classical
  rw [degree_gate_weighted_adj_total _ _ hT]
  congr 1
  have H (q : Offer) : (1+u q)*(∑ e∈q.edges.toFinset,(1+v e))=
       (3+3*u q)+(∑ e∈q.edges.toFinset,v e)+u q*(∑ e∈q.edges.toFinset,v e) := by
    rw [sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,degree_gate_offer_card]
    push_cast
    ring
  simp_rw [H,sum_add_distrib]
  rw [degree_gate_face_incidence_exchange _ _ hT v,←mul_sum,Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms degree_gate_weighted_adj_linearize
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

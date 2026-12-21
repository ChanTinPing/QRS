module

public import TerminalEdgeMassNativePrefixWeightedMatrix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_weighted_adj_total (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h : ℝ) (W : Offer→ℝ) (b : Edge→ℝ) :
    (∑ e∈G.toFinset,∑ f∈G.toFinset,degreeGateWeightedAdj T h W b e f)=
      (2/h)*(∑ q∈T,W q*∑ e∈q.edges.toFinset,b e) := by
  classical
  let R := G.toFinset
  have hF (e : Edge) :
      (∑ f∈R,degreeGateWeightedAdj T h W b e f)=
      (2/h)*∑ q∈T,if e∈q.edges then W q*b e else 0 := by
    have H := (degree_gate_face_weighted_matrix G T hT h W b (fun _=>1) e).symm
    simp only [mul_one] at H
    rw [H,degreeGateFaceWeightedAction]
    have hi (q : Offer) (hq : q∈T.filter (fun q=>e∈q.edges)) :
        (∑ _∈q.edges.toFinset.erase e,(1:ℝ))=2 := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem
        (List.mem_toFinset.mpr (mem_filter.mp hq).2),degree_gate_offer_card]
      norm_num
    rw [sum_congr rfl (fun q hq=>congrArg (fun x=> W q*x) (hi q hq)),sum_filter]
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro q _
    split_ifs <;> ring
  change (∑ e∈R,∑ f∈R,degreeGateWeightedAdj T h W b e f)=_
  simp_rw [hF,←mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [←sum_filter,←mul_sum]
  have he : R.filter (fun e=>e∈q.edges)=q.edges.toFinset := by
    ext e
    simp only [mem_filter,List.mem_toFinset,R]
    exact ⟨And.right,fun k=>⟨eligible_iff_edges.mp (hT q hq) e k,k⟩⟩
  rw [he]

#print axioms degree_gate_weighted_adj_total
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

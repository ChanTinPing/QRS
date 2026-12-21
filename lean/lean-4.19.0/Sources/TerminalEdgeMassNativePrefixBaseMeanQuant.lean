module

public import TerminalEdgeMassNativePrefixPhysicalBaseMean
public import TerminalEdgeMassNativePrefixStableScalar
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_log_one_sub_abs (y ε : ℝ) (h : |y|≤ε) (hε : ε≤1/2) :
    |Real.log (1-y)|≤2*ε := by
  have hy : |y|<1 := lt_of_le_of_lt (h.trans hε) (by norm_num)
  have H := Real.abs_log_sub_add_sum_range_le hy 0
  simp only [range_zero,sum_empty,zero_add,pow_one] at H
  have hP : 0<1-|y| := sub_pos.mpr hy
  refine H.trans ((div_le_iff₀ hP).mpr ?_)
  have he₀ := (abs_nonneg y).trans h
  nlinarith only [h,mul_nonneg he₀ (show (0:ℝ)≤1-2*|y| by linarith only [h,hε])]

set_option maxHeartbeats 850000 in
theorem degree_gate_actual_base_force_log_envelope
    (G : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible G q)
    (h δ Z ε : ℝ) (hh : 0<h) (hδ : 0≤δ) (hZ : 0≤Z) (hε : 0≤ε) (hε' : ε≤1/2)
    (hL : 2*Z+6*ε≤1)
    (z : Edge→ℝ) (y : Edge→Offer→ℝ) (hz : ∀ e∈G.toFinset,|z e|≤Z)
    (hy : ∀ q∈T,∀ e∈q.edges.toFinset,|y e q|≤ε)
    (hRow : ∀ e∈G.toFinset,|degreeGateIncDegree T e/h-1|≤δ) :
    let P (q : Offer) (e : Edge) := Real.exp (degreeGateAmbientFaceLog z q-z e)/degreeGateFaceDenom y q
    |((G.toFinset.card:ℝ)-(∑ q∈T,∑ e∈q.edges.toFinset,P q e)/h)+2*(∑ e∈G.toFinset,z e)|≤
      |(G.toFinset.card:ℝ)-3*(T.card:ℝ)/h|+
        (3*(T.card:ℝ)/h)*((2*Z+6*ε)^2+6*ε)+2*(G.toFinset.card:ℝ)*δ*Z := by
  intro P
  let F (q : Offer) (e : Edge) :=
    (∑ f∈q.edges.toFinset,(z f-Real.log (1-y f q)))-z e
  have hExp (q : Offer) (hq : q∈T) (e : Edge) : Real.exp (F q e)=P q e := by
    have hP (f : Edge) (hf : f∈q.edges.toFinset) : y f q<1 :=
      ((le_abs_self _).trans (hy q hq f hf)).trans_lt (hε'.trans_lt (by norm_num))
    have H := degree_gate_aggregate_log_jet_value (fun f=>DegreeGateParameterJet.const (z f))
      (fun f q=>DegreeGateParameterJet.const (y f q)) q 0 (by simpa only [DegreeGateParameterJet.const] using hP)
    simp only [degreeGateAggregateLogJet,DegreeGateParameterJet.affineSum,DegreeGateParameterJet.add,
      DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub,DegreeGateParameterJet.const,zero_add,
      ←sub_eq_add_neg] at H
    unfold F P
    rw [Real.exp_sub,H,Real.exp_sub]
    ring
  have hF (q : Offer) (hq : q∈T) (e : Edge) (he : e∈q.edges.toFinset) :
      |F q e|≤2*Z+6*ε ∧ |F q e-((∑ f∈q.edges.toFinset,z f)-z e)|≤6*ε := by
    have hExp (q : Offer) (e : Edge) :
        F q e=((∑ f∈q.edges.toFinset,z f)-z e)-(∑ f∈q.edges.toFinset,Real.log (1-y f q)) := by
      simp only [F,sum_sub_distrib]
      ring
    have hLog : |∑ f∈q.edges.toFinset,Real.log (1-y f q)|≤6*ε := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f hf=>degree_gate_log_one_sub_abs (y f q) ε (hy q hq f hf) hε').trans_eq ?_)
      rw [Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]
      ring
    have hZ' : |(∑ f∈q.edges.toFinset,z f)-z e|≤2*Z := by
      have hZeq : (∑ f∈q.edges.toFinset,z f)-z e=∑ f∈q.edges.toFinset.erase e,z f := by
        linarith only [sum_erase_add q.edges.toFinset (f:=z) he]
      rw [hZeq]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun f hf=>hz f ?_)).trans_eq ?_)
      · exact List.mem_toFinset.mpr (eligible_iff_edges.mp (hT q hq) f (List.mem_toFinset.mp (mem_erase.mp hf).2))
      · rw [Finset.sum_const,nsmul_eq_mul,card_erase_of_mem he,degree_gate_offer_card]
        norm_num
    rw [hExp]
    exact ⟨(abs_sub _ _).trans (add_le_add hZ' hLog),by
      rw [show ((∑ f∈q.edges.toFinset,z f)-z e)-(∑ f∈q.edges.toFinset,Real.log (1-y f q))-
          ((∑ f∈q.edges.toFinset,z f)-z e)=-(∑ f∈q.edges.toFinset,Real.log (1-y f q)) by ring,abs_neg]
      exact hLog⟩
  have H := degree_gate_base_mean_force G T hT h hh z F (2*Z+6*ε) (6*ε) Z (by positivity) hL
    (by positivity) hF hz δ hδ hRow
  have hSum : (∑ q∈T,∑ e∈q.edges.toFinset,Real.exp (F q e))=
      ∑ q∈T,∑ e∈q.edges.toFinset,P q e :=
    sum_congr rfl fun q hq=>sum_congr rfl fun e _=>hExp q hq e
  rwa [hSum] at H

#print axioms degree_gate_actual_base_force_log_envelope
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

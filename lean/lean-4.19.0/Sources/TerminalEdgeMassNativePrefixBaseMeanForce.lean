module

public import TerminalEdgeMassNativePrefixWeightedLinearize
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_base_mean_force (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h : ℝ) (hh : 0<h)
    (z : Edge→ℝ) (Y : Offer→Edge→ℝ) (L D Z : ℝ) (_hD : 0≤D)
    (hL1 : L≤1) (_hL : 0≤L)
    (hLin : ∀ q∈T,∀ e∈q.edges.toFinset,|Y q e|≤L ∧
      |Y q e-((∑ f∈q.edges.toFinset,z f)-z e)|≤D)
    (hZ : ∀ e∈G.toFinset,|z e|≤Z)
    (δ : ℝ) (hδ : 0≤δ)
    (hRow : ∀ e∈G.toFinset,|degreeGateIncDegree T e/h-1|≤δ) :
    |((G.toFinset.card:ℝ)-(∑ q∈T,∑ e∈q.edges.toFinset,Real.exp (Y q e))/h)+
      2*(∑ e∈G.toFinset,z e)|≤
      |(G.toFinset.card:ℝ)-3*(T.card:ℝ)/h|+
        (3*(T.card:ℝ)/h)*(L^2+D)+2*(G.toFinset.card:ℝ)*δ*Z := by
  let R := G.toFinset
  let E (q : Offer) (e : Edge) := Real.exp (Y q e)-1-((∑ f∈q.edges.toFinset,z f)-z e)
  have hE (q : Offer) (hq : q∈T) (e : Edge) (he : e∈q.edges.toFinset) : |E q e|≤L^2+D := by
    have H := (hLin q hq e he)
    have hz := Real.abs_exp_sub_one_sub_id_le (H.1.trans hL1)
    have hSq : (Y q e)^2≤L^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y q e)) H.1 2
    dsimp only [E]
    have hEq : Real.exp (Y q e)-1-((∑ f∈q.edges.toFinset,z f)-z e)=
      (Real.exp (Y q e)-1-Y q e)+(Y q e-((∑ f∈q.edges.toFinset,z f)-z e)) := by ring
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add (hz.trans hSq) H.2)
  have hTotal :
      |∑ q∈T,∑ e∈q.edges.toFinset,E q e|≤3*(T.card:ℝ)*(L^2+D) := by
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun q _=>abs_sum_le_sum_abs _ _))).trans ?_
    have hC (q : Offer) (hq : q∈T) :
       (∑ e∈q.edges.toFinset,|E q e|)≤3*(L^2+D) := by
      refine (sum_le_sum (hE q hq)).trans_eq ?_
      rw [Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]
      norm_num
    exact (sum_le_sum hC).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; ring)
  have hExpand (q : Offer) :
      (∑ e∈q.edges.toFinset,Real.exp (Y q e)) =
        3+2*(∑ e∈q.edges.toFinset,z e)+(∑ e∈q.edges.toFinset,E q e) := by
    have he (e : Edge) : Real.exp (Y q e) =
        1+(∑ f∈q.edges.toFinset,z f)-z e+E q e := by dsimp [E]; ring
    simp only [he,sum_add_distrib,sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]
    push_cast
    ring
  have hMean :
      |∑ e∈R,(degreeGateIncDegree T e/h-1)*z e|≤(R.card:ℝ)*δ*Z := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hz (e : Edge) (he : e∈R) : |(degreeGateIncDegree T e/h-1)*z e|≤δ*Z := by
      rw [abs_mul]
      exact mul_le_mul (hRow e he) (hZ e he) (abs_nonneg _) hδ
    exact (sum_le_sum hz).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; ring)
  have hInc :
      (∑ e∈R,(degreeGateIncDegree T e/h-1)*z e)=
      (∑ e∈R,degreeGateIncDegree T e*z e)/h-(∑ e∈R,z e) := by
    simp_rw [sub_mul,div_mul_eq_mul_div,sum_sub_distrib,one_mul,Finset.sum_div]
  have hEq :
       ((R.card:ℝ)-(∑ q∈T,∑ e∈q.edges.toFinset,Real.exp (Y q e))/h)+2*(∑ e∈R,z e)=
       ((R.card:ℝ)-3*(T.card:ℝ)/h)-
        (∑ q∈T,∑ e∈q.edges.toFinset,E q e)/h-
        2*(∑ e∈R,(degreeGateIncDegree T e/h-1)*z e) := by
    simp only [hExpand,sum_add_distrib,←mul_sum,Finset.sum_const,nsmul_eq_mul]
    rw [degree_gate_face_incidence_exchange _ _ hT z,hInc]
    ring
  rw [hEq]
  have hD' : |(∑ q∈T,∑ e∈q.edges.toFinset,E q e)/h|≤
      (3*(T.card:ℝ)/h)*(L^2+D) := by
    rw [abs_div,abs_of_pos hh]
    exact (div_le_div_of_nonneg_right hTotal hh.le).trans_eq (by ring)
  have hM' : |2*(∑ e∈R,(degreeGateIncDegree T e/h-1)*z e)|≤
      2*(R.card:ℝ)*δ*Z := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left hMean (by norm_num)).trans_eq (by ring)
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl hD')) hM')

#print axioms degree_gate_base_mean_force
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

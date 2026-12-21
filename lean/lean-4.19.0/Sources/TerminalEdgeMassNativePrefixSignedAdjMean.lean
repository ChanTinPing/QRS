module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedNormalizedColumn
@[expose] public section

/-! For the actual symmetric live-triangle edge operator, a first-order
row-mass defect cannot turn into a first-order population mean error
when applied to another first-order defect. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def degreeGateAdjAct (R : Finset Edge) (T : Finset Offer) (h : ℝ)
    (f : Edge→ℝ) (e : Edge) : ℝ :=
  ∑ j∈R,degreeGateNormalizedAdj T h e j*f j

theorem degree_gate_normalized_adj_symm (T : Finset Offer) (h : ℝ) (e j : Edge) :
    degreeGateNormalizedAdj T h e j=degreeGateNormalizedAdj T h j e := by
  unfold degreeGateNormalizedAdj degreeGateTriangleAdj
  by_cases he : e=j
  · subst j; rfl
  · simp [he,Ne.symm he,and_comm]

theorem degree_gate_actual_adj_mean_error (G : Graph) (T : Finset Offer)
    (h : ℝ) (_hh : 0<h) (hLive : ∀ q∈T,Eligible G q)
    (δ B : ℝ) (hδ : 0≤δ) (_hB : 0≤B)
    (hRow : ∀ e∈G.toFinset,|degreeGateIncDegree T e/h-1|≤δ)
    (f : Edge→ℝ) (hF : ∀ e∈G.toFinset,|f e|≤B) :
    let R := G.toFinset
    |(∑ e∈R,degreeGateAdjAct R T h f e)-2*(∑ e∈R,f e)|≤
      (R.card:ℝ)*(2*δ*B) := by
  intro R
  have hEq : (∑ e∈R,degreeGateAdjAct R T h f e)=
      ∑ j∈R,(2*degreeGateIncDegree T j/h)*f j := by
    unfold degreeGateAdjAct
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp_rw [degree_gate_normalized_adj_symm T h _ j]
    rw [←sum_mul]
    unfold degreeGateNormalizedAdj
    rw [←sum_div,degree_gate_adj_row_sum G T hLive]
  rw [hEq,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [←show (∑ _∈R,2*δ*B)=(R.card:ℝ)*(2*δ*B) by simp]
  apply sum_le_sum
  intro e he
  rw [show (2*degreeGateIncDegree T e/h)*f e-2*f e=2*((degreeGateIncDegree T e/h-1)*f e) by ring]
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hRow e he) (hF e he) (abs_nonneg _) hδ) (by norm_num)

#print axioms degree_gate_actual_adj_mean_error

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

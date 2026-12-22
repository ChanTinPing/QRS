module

public import TerminalEdgeMassNativePrefixActualBaseStable
public import TerminalEdgeMassNativePrefixWeightedMeanBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_actual_weighted_mean_error (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h δ Z ε C : ℝ) (hh : 0<h)
    (hδ : 0≤δ) (hZ : 0≤Z) (hε : 0≤ε) (hε' : ε≤1/2)
    (hL : 3*Z+6*ε≤1)
    (z : Edge→ℝ) (y : Edge→Offer→ℝ) (hz : ∀ e∈G.toFinset,|z e|≤Z)
    (hy : ∀ q∈T,∀ e∈q.edges.toFinset,|y e q|≤ε)
    (hRow : ∀ e∈G.toFinset,|degreeGateIncDegree T e/h-1|≤δ ∧ degreeGateIncDegree T e≤2*h)
    (hzMean : |∑ e∈G.toFinset,z e|≤(G.toFinset.card:ℝ)*C) :
    let W := fun q=>Real.exp (∑ f∈q.edges.toFinset,(z f-Real.log (1-y f q)))
    let b := fun e=>Real.exp (-z e)
    let L := 3*Z+6*ε
    |(∑ e∈G.toFinset,∑ f∈G.toFinset,(degreeGateWeightedAdj T h W b e f-degreeGateNormalizedAdj T h e f))|≤
      2*((3*(T.card:ℝ)/h)*(5*L^2+6*ε)+(G.toFinset.card:ℝ)*(2*(C+δ*(2*L))+2*Z^2)) := by
  intro W b L
  let X (q : Offer) := ∑ f∈q.edges.toFinset,(z f-Real.log (1-y f q))
  let u (q : Offer) := W q-1
  let v (e : Edge) := b e-1
  have hL₀ : 0≤L := by dsimp [L]; positivity
  have hLL : L≤1 := hL
  have hZL : Z≤L := by dsimp [L]; linarith
  have hX (q : Offer) (hq : q∈T) :
      |X q|≤L ∧ |X q-(∑ e∈q.edges.toFinset,z e)|≤6*ε := by
    have he (f : Edge) (hf : f∈q.edges.toFinset) : f∈G.toFinset :=
      List.mem_toFinset.mpr (eligible_iff_edges.mp (hT q hq) f (List.mem_toFinset.mp hf))
    have hLog : |∑ f∈q.edges.toFinset,Real.log (1-y f q)|≤6*ε := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f hf=>degree_gate_log_one_sub_abs (y f q) ε (hy q hq f hf) hε').trans_eq ?_)
      rw [Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]; ring
    have hZ' : |∑ f∈q.edges.toFinset,z f|≤3*Z := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun f hf=>hz f (he f hf)).trans_eq ?_)
      rw [Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]; norm_num
    simp only [X,sum_sub_distrib,sub_sub_cancel_left,abs_neg]
    exact ⟨(abs_sub _ _).trans (add_le_add hZ' hLog),hLog⟩
  have hExp (x P : ℝ) (hx : |x|≤P) (hP : P≤1) :
      |Real.exp x-1|≤2*P ∧ |Real.exp x-1-x|≤P^2 := by
    have Ha := Real.abs_exp_sub_one_sub_id_le (hx.trans hP)
    have Hs : x^2≤P^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    constructor
    · rw [show Real.exp x-1=(Real.exp x-1-x)+x by ring]
      refine (abs_add_le _ _).trans ((add_le_add (Ha.trans Hs) hx).trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_left hP ((abs_nonneg x).trans hx)]
    · exact Ha.trans Hs
  have hU (q : Offer) (hq : q∈T) : |u q|≤2*L := (hExp (X q) L (hX q hq).1 hLL).1
  have hUL (q : Offer) (hq : q∈T) :
      |u q-(∑ e∈q.edges.toFinset,z e)|≤L^2+6*ε := by
    have H := (hExp (X q) L (hX q hq).1 hLL).2
    change |u q-X q|≤L^2 at H
    rw [show u q-(∑ e∈q.edges.toFinset,z e)=(u q-X q)+(X q-(∑ e∈q.edges.toFinset,z e)) by ring]
    exact (abs_add_le _ _).trans (add_le_add H (hX q hq).2)
  have hV (e : Edge) (he : e∈G.toFinset) : |v e|≤2*L ∧ |v e+z e|≤Z^2 ∧ |z e|≤2*L := by
    have H := hExp (-z e) Z (by simpa only [abs_neg] using hz e he) (hZL.trans hLL)
    exact ⟨H.1.trans (by linarith),by
      simpa only [v,b,sub_neg_eq_add] using H.2,(hz e he).trans (by linarith)⟩
  have H := degree_gate_weighted_sum_error_budget G T hT h hh u v z (L^2+6*ε) (Z^2) C δ (2*L)
    (by positivity) (fun e he=>(hRow e he).2) (fun e he=>(hRow e he).1) hδ hU hV hzMean hUL
  have hUVW (q : Offer) : 1+u q=W q := by dsimp [u]; ring
  have hUVb (e : Edge) : 1+v e=b e := by dsimp [v]; ring
  simp only [hUVW,hUVb] at H
  have hExact (e f : Edge) :
      degreeGateNormalizedAdj T h e f=degreeGateWeightedAdj T h (fun _=>1) (fun _=>1) e f := by
    unfold degreeGateNormalizedAdj degreeGateTriangleAdj degreeGateWeightedAdj
    by_cases H : e=f
    · simp [H]
    · simp [H,Ne.symm H,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_comm]
  have hA : (∑ e∈G.toFinset,∑ f∈G.toFinset,degreeGateNormalizedAdj T h e f)=6*(T.card:ℝ)/h := by
    simp only [hExact]
    rw [degree_gate_weighted_adj_total G T hT]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,degree_gate_offer_card]
    push_cast
    ring
  simp only [sum_sub_distrib,hA]
  exact H.trans_eq (by ring)

#print axioms degree_gate_actual_weighted_mean_error
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TerminalEdgeMassNativePrefixWeightedLinearize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_weighted_sum_error_budget (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h : ℝ) (hh : 0<h)
    (u : Offer→ℝ) (v z : Edge→ℝ) (eU eV eZ δ B : ℝ) (hB : 0≤B)
    (hD : ∀ e∈G.toFinset,degreeGateIncDegree T e≤2*h)
    (hD' : ∀ e∈G.toFinset,|degreeGateIncDegree T e/h-1|≤δ) (hδ : 0≤δ)
    (hu : ∀ q∈T,|u q|≤B)
    (hv : ∀ e∈G.toFinset,|v e|≤B ∧ |v e+z e|≤eV ∧ |z e|≤B)
    (hz : |∑ e∈G.toFinset,z e|≤(G.toFinset.card:ℝ)*eZ)
    (huLinear : ∀ q∈T,|u q-(∑ e∈q.edges.toFinset,z e)|≤eU) :
    |(∑ e∈G.toFinset,∑ f∈G.toFinset,degreeGateWeightedAdj T h (fun q=>1+u q) (fun e=>1+v e) e f)-
      6*(T.card:ℝ)/h|≤
      2*((3*(T.card:ℝ)/h)*(eU+B^2)+(G.toFinset.card:ℝ)*(2*(eZ+δ*B)+2*eV)) := by
  classical
  let R := G.toFinset
  let d := degreeGateIncDegree T
  let Z := ∑ e∈R,d e*z e
  let U := ∑ q∈T,u q
  let V := ∑ e∈R,d e*v e
  let C := ∑ q∈T,u q*(∑ e∈q.edges.toFinset,v e)
  have hU : |U-Z|≤(T.card:ℝ)*eU := by
    dsimp [U,Z,d,R]
    rw [←degree_gate_face_incidence_exchange _ _ hT z,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum huLinear).trans_eq (by simp))
  have hV : |V+Z|≤(R.card:ℝ)*(2*h*eV) := by
    have hD₀ (e : Edge) : 0≤d e := by simp [d,degreeGateIncDegree]
    have hVE (e : Edge) (he : e∈R) : |d e*(v e+z e)|≤2*h*eV := by
      rw [abs_mul,abs_of_nonneg (hD₀ e)]
      exact mul_le_mul (hD e he) (hv e he).2.1 (abs_nonneg _) (by positivity)
    dsimp only [V,Z]
    simp only [←sum_add_distrib,←mul_add]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hVE).trans_eq (by simp))
  have hZ' : |Z/h|≤(R.card:ℝ)*(eZ+δ*B) := by
    have hZeq : Z/h=(∑ e∈R,z e)+(∑ e∈R,(d e/h-1)*z e) := by
      dsimp [Z]
      simp_rw [Finset.sum_div,sub_mul,div_mul_eq_mul_div,one_mul,sum_sub_distrib]
      ring
    have hApp : |∑ e∈R,(d e/h-1)*z e|≤(R.card:ℝ)*δ*B := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have E (e : Edge) (he : e∈R) : |(d e/h-1)*z e|≤δ*B := by
        rw [abs_mul]; exact mul_le_mul (hD' e he) (hv e he).2.2 (abs_nonneg _) hδ
      exact (sum_le_sum E).trans_eq (by simp [mul_assoc])
    rw [hZeq]
    exact (abs_add_le _ _).trans ((add_le_add hz hApp).trans_eq (by ring))
  have hC : |C|≤3*(T.card:ℝ)*B^2 := by
    dsimp [C]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hP (q : Offer) (hq : q∈T) : |u q*(∑ e∈q.edges.toFinset,v e)|≤3*B^2 := by
      have hR : |∑ e∈q.edges.toFinset,v e|≤3*B := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hh (e : Edge) (he : e∈q.edges.toFinset) : |v e|≤B :=
          (hv e (List.mem_toFinset.mpr (eligible_iff_edges.mp (hT q hq) e (List.mem_toFinset.mp he)))).1
        exact (sum_le_sum hh).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul,degree_gate_offer_card]; norm_num)
      rw [abs_mul]
      exact (mul_le_mul (hu q hq) hR (abs_nonneg _) hB).trans_eq (by ring)
    exact (sum_le_sum hP).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; ring)
  rw [degree_gate_weighted_adj_linearize _ _ hT]
  have hEq : (2/h)*(3*(T.card:ℝ)+3*U+V+C)-6*(T.card:ℝ)/h=
      2*(3*((U-Z)/h)+(V+Z)/h+2*(Z/h)+C/h) := by ring
  change |(2/h)*(3*(T.card:ℝ)+3*U+V+C)-6*(T.card:ℝ)/h|≤_
  rw [hEq]
  have hp (x : ℝ) (k : ℝ) (hk : 0≤k) : |k*x|=k*|x| := by rw [abs_mul,abs_of_nonneg hk]
  have q1 := div_le_div_of_nonneg_right hU hh.le
  have q2 := div_le_div_of_nonneg_right hV hh.le
  have q3 := div_le_div_of_nonneg_right hC hh.le
  rw [←abs_of_pos hh,←abs_div] at q1 q2 q3
  rw [hp _ 2 (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have H := (abs_add_le (3*((U-Z)/h)+(V+Z)/h+2*(Z/h)) (C/h)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (by simpa only [hp _ 3 (by norm_num)] using mul_le_mul_of_nonneg_left q1 (by norm_num : (0:ℝ)≤3)) q2))
      (by simpa only [hp _ 2 (by norm_num)] using mul_le_mul_of_nonneg_left hZ' (by norm_num : (0:ℝ)≤2)))) q3)
  refine H.trans_eq ?_
  rw [abs_of_pos hh]
  change _ = (3*(T.card:ℝ)/h)*(eU+B^2)+(R.card:ℝ)*(2*(eZ+δ*B)+2*eV)
  field_simp
  ring

#print axioms degree_gate_weighted_sum_error_budget
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

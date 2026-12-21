module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstCatalogue
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem degree_gate_jet_denom_linear_bound (x A : ℝ) (F : DegreeGateParameterJet) (a : ℝ)
    (hA : 0≤A) (hx : |x|≤A) (h0 : F.v a≤1/2) :
    |x/(1-F.v a)|≤2*A := by
  have hp : 0<1-F.v a := by linarith
  rw [abs_div,abs_of_nonneg hp.le,div_le_iff₀ hp]
  exact hx.trans (by nlinarith only [mul_nonneg hA (show 0≤1-2*F.v a by linarith)])

theorem degree_gate_jet_denom_second_correction (F : DegreeGateParameterJet) (a N : ℝ)
    (hN : 0≤N) (h₁ : |F.d a|≤N) (h0 : F.v a≤1/2) :
    |degreeGateLogDenomDD F.v F.d F.dd a-F.dd a/(1-F.v a)|≤4*N^2 := by
  unfold degreeGateLogDenomDD
  rw [add_sub_cancel_left,←div_pow,abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (degree_gate_jet_denom_linear_bound _ N F a hN h₁ h0) 2)
    |>.trans_eq (by ring)

theorem degree_gate_jet_denom_third_correction (F : DegreeGateParameterJet) (a N M : ℝ)
    (hN : 0≤N) (hM : 0≤M) (h₁ : |F.d a|≤N) (h₂ : |F.dd a|≤M) (h0 : F.v a≤1/2) :
    |degreeGateLogDenomDDD F.v F.d F.dd F.ddd a-F.ddd a/(1-F.v a)|≤12*N*M+16*N^3 := by
  unfold degreeGateLogDenomDDD
  let c := 1-F.v a
  have hEq : F.ddd a/c+3*F.d a*F.dd a/c^2+2*(F.d a)^3/c^3-F.ddd a/c =
      3*(F.d a/c)*(F.dd a/c)+2*(F.d a/c)^3 := by
    simp only [div_eq_mul_inv,mul_pow,inv_pow]
    ring
  change |F.ddd a/c+3*F.d a*F.dd a/c^2+2*(F.d a)^3/c^3-F.ddd a/c|≤_
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hN' : |F.d a/c|≤2*N := degree_gate_jet_denom_linear_bound _ N F a hN h₁ h0
  have hM' : |F.dd a/c|≤2*M := degree_gate_jet_denom_linear_bound _ M F a hM h₂ h0
  have hx := mul_le_mul (mul_le_mul_of_nonneg_left hN' (show (0:ℝ)≤3 by norm_num)) hM'
    (abs_nonneg _) (by positivity)
  have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hN' 3) (show (0:ℝ)≤2 by norm_num)
  exact (add_le_add hx hy).trans_eq (by ring)

end
end JSP960.BookPrivateCavity

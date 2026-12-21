module

public import TrueFourCyclePrefixSignedGradientNative
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology
noncomputable section

theorem native_degree_model_q_square {h : ℝ} (hh : 0<h) :
    (degreeGateModelQ h 1)^2=(1+2*h)⁻¹ := by
  unfold degreeGateModelQ
  rw [show 1+2*h*1=1+2*h by ring,pow_two,←Real.exp_add]
  rw [show -(Real.log (1+2*h)/2)+ -(Real.log (1+2*h)/2)= -Real.log (1+2*h) by ring]
  rw [Real.exp_neg,Real.exp_log (by linarith)]

theorem nominal_center_div_model_close {N p h : ℝ} (hN : 0<N) (hp : 0<p) (hh : 0<h)
    (he : h=N*p^2) :
    let c := √(N/2)/N
    let R := degreeGateModelQ h 1
    |c/R-p|≤p/(2*h) := by
  intro c R
  have hc : 0<c := div_pos (Real.sqrt_pos.mpr (by positivity)) hN
  have hR : 0<R := by unfold R degreeGateModelQ; positivity
  let x := c/R/p
  have hx : 0<x := div_pos (div_pos hc hR) hp
  have hr2 := native_degree_model_q_square hh
  change R^2=(1+2*h)⁻¹ at hr2
  have hc2 : c^2=1/(2*N) := by
    unfold c
    rw [div_pow,Real.sq_sqrt (by positivity : 0≤N/2)]
    field_simp
    ring
  have hX : x^2=1+1/(2*h) := by
    unfold x
    rw [div_pow,div_pow,hc2,hr2,div_inv_eq_mul]
    field_simp [hp.ne',hN.ne',hh.ne']
    linear_combination (2+4*h)*he
  have hOne : 1≤x := by
    nlinarith only [hX,hx,show 0≤1/(2*h) by positivity]
  have hAbs : |x-1|≤1/(2*h) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hOne)]
    nlinarith only [hX,hOne,sq_nonneg (x-1)]
  have H : c/R-p=p*(x-1) := by unfold x; field_simp; ring
  rw [H,abs_mul,abs_of_pos hp,div_eq_mul_inv]
  simpa only [one_div] using mul_le_mul_of_nonneg_left hAbs hp.le

theorem native_center_relative_shift_of_nominal {N p h c ρ : ℝ}
    (hN : 0<N) (hp : 0<p) (hh : 1≤h) (he : h=N*p^2) (hρ : 0≤ρ)
    (hc : |c-√(N/2)/N|≤ρ*(√(N/2)/N)) :
    |c/degreeGateModelQ h 1-p|≤(2*ρ+1/(2*h))*p := by
  let c₀ := √(N/2)/N
  let R := degreeGateModelQ h 1
  have hR : 0<R := by unfold R degreeGateModelQ; positivity
  have h0 : 0<h := zero_lt_one.trans_le hh
  have hT := nominal_center_div_model_close hN hp h0 he
  change |c₀/R-p|≤p/(2*h) at hT
  have hK : c₀/R≤2*p := by
    have H := (abs_le.mp hT).2
    have J : p/(2*h)≤p := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)])
    linarith only [H,J]
  have hE : c/R-p = (c-c₀)/R+(c₀/R-p) := by ring
  rw [hE]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hR]
  have hEt := div_le_div_of_nonneg_right hc hR.le
  have hK' := mul_le_mul_of_nonneg_left hK hρ
  rw [mul_div_assoc] at hEt
  change |c-c₀|/R≤ρ*(c₀/R) at hEt
  simp only [div_eq_mul_inv,one_mul] at hT hEt hK' ⊢
  nlinarith only [hEt,hK',hT]

#print axioms native_center_relative_shift_of_nominal
end
end JSP960.TrueFourCycle

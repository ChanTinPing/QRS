module

public import TrueFourCycleSameMOrdinaryJumpEnvelope
@[expose] public section

/-! Source-only arithmetic of one accepted private C4 jump. -/
namespace JSP960.TrueFourCycle
open Real
noncomputable section

theorem ordinary_prestate_box_numbers (x k P q : ℝ)
    (hx : 1≤x) (hk : 1≤k) (hP : 1≤P) (hq : 0≤q) (hqx : q*x≤4) :
    let A := 3*P/k
    let d := 3*x*k
    let R := 13*P*x
    let K := 128*P^2
    A*d+x^2*q≤R ∧ A^2*(2*k^2)+2*A*q*d+x^2*q^2≤K ∧ (A+q)^2≤K := by
  intro A d R K
  have hk' : 0<k := zero_lt_one.trans_le hk
  have hx' : 0<x := zero_lt_one.trans_le hx
  have hP' : 0<P := zero_lt_one.trans_le hP
  have hQ : 0≤q*x := mul_nonneg hq hx'.le
  have hEq : A*d=9*P*x := by
    unfold A d
    field_simp [hk'.ne']
    ring
  have hEq2 : A^2*(2*k^2)=18*P^2 := by
    unfold A
    field_simp [hk'.ne']
    ring
  have hB : (q*x)^2≤4^2 := pow_le_pow_left₀ hQ hqx 2
  have hQ' : q≤4 := (le_mul_of_one_le_right hq hx).trans hqx
  have hA : 0≤A := by unfold A; positivity
  have hA' : A≤3*P := by
    apply (div_le_iff₀ hk').mpr
    exact le_mul_of_one_le_right (by positivity) hk
  have hAP : A+q≤7*P := by linarith only [hA',hQ',hP]
  refine ⟨?_,?_,?_⟩
  · rw [hEq]
    change 9*P*x+x^2*q≤13*P*x
    have H := mul_le_mul_of_nonneg_left hqx hx'.le
    nlinarith only [H,mul_nonneg hx'.le (sub_nonneg.mpr hP)]
  · have hMid : 2*A*q*d=18*P*(q*x) := by
      calc
        _ = 2*(A*d)*q := by ring
        _ = _ := by rw [hEq]; ring
    rw [hEq2,hMid]
    change 18*P^2+18*P*(q*x)+x^2*q^2≤128*P^2
    have H := mul_le_mul_of_nonneg_left hqx (mul_nonneg (by norm_num : (0:ℝ)≤18) hP'.le)
    have hPP : P≤P^2 := by rw [pow_two]; exact le_mul_of_one_le_right hP'.le hP
    nlinarith only [H,hB,hPP,hP]
  · have H := pow_le_pow_left₀ (add_nonneg hA hq) hAP 2
    change (A+q)^2≤128*P^2
    nlinarith only [H,sq_nonneg P]

theorem ordinary_prestate_jump_numbers (x k P L : ℝ)
    (hx : 1≤x) (hk : 1≤k) (hP : 1≤P) (hL : 0≤L) (hL' : L≤2*P/k) :
    (3/4:ℝ)*(128*P^2)*L^2≤384*P^4/k^2 ∧
    (1/2:ℝ)*(13*P*x)*(128*P^2)*L+(3/4:ℝ)*(128*P^2)*L^2≤2048*P^4*x/k := by
  have hk' : 0<k := zero_lt_one.trans_le hk
  have hx' : 0<x := zero_lt_one.trans_le hx
  have hP' : 0<P := zero_lt_one.trans_le hP
  have hM2 := pow_le_pow_left₀ hL hL' 2
  have hT : (3/4:ℝ)*(128*P^2)*L^2≤384*P^4/k^2 :=
    (mul_le_mul_of_nonneg_left hM2 (by positivity : (0:ℝ)≤(3/4:ℝ)*(128*P^2))).trans_eq (by ring)
  have hA : (1/2:ℝ)*(13*P*x)*(128*P^2)*L≤1664*P^4*x/k :=
    (mul_le_mul_of_nonneg_left hL' (by positivity : (0:ℝ)≤(1/2:ℝ)*(13*P*x)*(128*P^2))).trans_eq (by ring)
  have hInv : k⁻¹≤x := (inv_le_one_of_one_le₀ hk).trans hx
  have hR : 384*P^4/k^2≤384*P^4*x/k := by
    calc
      _ = (384*P^4/k)*k⁻¹ := by ring
      _ ≤ (384*P^4/k)*x := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  refine ⟨hT,?_⟩
  exact (add_le_add hA (hT.trans hR)).trans_eq (by ring)

#print axioms ordinary_prestate_box_numbers
#print axioms ordinary_prestate_jump_numbers
end
end JSP960.TrueFourCycle

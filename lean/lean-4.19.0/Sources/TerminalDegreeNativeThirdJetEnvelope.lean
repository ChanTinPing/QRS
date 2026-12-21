module

public import TerminalDegreeNativeThirdJetAlgebra
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

private theorem native_third_power_div_drop {h b : ℝ} (hh : 1≤h) (hb : 0≤b)
    {j k : ℕ} (hjk : j≤k) : b/h^k≤b/h^j :=
  div_le_div_of_nonneg_left hb (pow_pos (zero_lt_one.trans_le hh) _) (pow_le_pow_right₀ hh hjk)

private theorem native_third_coeff_pow_mono {P : ℝ} (hP : 1≤P) {k : ℕ} (hk : k≤6) :
    P^k≤nativeThirdJetQ P := by
  unfold nativeThirdJetQ
  refine (pow_le_pow_right₀ hP hk).trans ?_
  exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hP) _) (by norm_num)

private theorem native_third_q_le_f {P : ℝ} (hP : 1≤P) : nativeThirdJetQ P≤nativeThirdJetF P := by
  unfold nativeThirdJetF
  apply le_mul_of_one_le_left (by unfold nativeThirdJetQ; positivity)
  have h : 1≤P^5 := one_le_pow₀ hP
  linarith only [h]

set_option maxHeartbeats 5000000 in
theorem native_third_ordinary_envelope (P h X S : ℝ) (hP : 1≤P) (hh : 1≤h)
    (hS : 0≤S) (hSX : S≤X) (hXP : X≤P) :
    let f := nativeThirdOrdinaryF P h
    let z := nativeThirdOrdinaryZ P h
    let U := 2*X*S*(f+48*S*z)
    U≤nativeThirdJetF P/h^3 ∧ 2*S*(4/h*U+z)≤nativeThirdJetF P/h^3 := by
  intro f z U
  let Q := nativeThirdJetQ P
  have hP0 : 0≤P := zero_le_one.trans hP
  have hX0 : 0≤X := hS.trans hSX
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hQ0 : 0≤Q := by unfold Q nativeThirdJetQ; positivity
  have hpq : Q≤P*Q := le_mul_of_one_le_left hQ0 hP
  have hp2 : P^2≤P*Q := (native_third_coeff_pow_mono hP (show 2≤6 by norm_num)).trans hpq
  have hp3 : P^3≤P*Q := (native_third_coeff_pow_mono hP (show 3≤6 by norm_num)).trans hpq
  have hf : f≤6000*(P*Q)/h^3 := by
    have he : f=(912*P*Q+3392*P^3+144*Q+1368*P^2)/h^3 :=
      (native_third_ordinary_sources P h).1
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [hpq,hp2,hp3,mul_nonneg hP0 hQ0]) (by positivity)
  have hz : z≤1400*(P*Q)/h^3 := by
    have he : z=(264*P*Q+784*P^3)/h^4+(36*Q+264*P^2)/h^3 :=
      (native_third_ordinary_sources P h).2
    rw [he]
    refine (add_le_add_right (native_third_power_div_drop hh (show 0≤264*P*Q+784*P^3 by positivity)
      (show 3≤4 by norm_num)) _).trans ?_
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hpq,hp2,hp3,mul_nonneg hP0 hQ0]) (by positivity)
  have hz0 : 0≤z := by unfold z nativeThirdOrdinaryZ nativeThirdJetQ; positivity
  have hf0 : 0≤f := by unfold f nativeThirdOrdinaryF nativeThirdJetQ; positivity
  have hSP : S≤P := hSX.trans hXP
  have hFront : 2*X*S≤2*P^2 := by
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hXP hSP hS hP0) (by norm_num)
  have hInner : f+48*S*z≤73200*(P^2*Q)/h^3 := by
    have hMult := mul_le_mul (mul_le_mul_of_nonneg_left hSP (show (0:ℝ)≤48 by norm_num))
      hz hz0 (by positivity : 0≤48*P)
    have hPQ : P*Q≤P^2*Q := by rw [pow_two,mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hP0 hQ0) hP
    calc
      _ ≤ 6000*(P*Q)/h^3+(48*P)*(1400*(P*Q)/h^3) := add_le_add hf hMult
      _ ≤ 6000*(P^2*Q)/h^3+(48*P)*(1400*(P*Q)/h^3) :=
        add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPQ (show 0≤(6000:ℝ) by norm_num)) (pow_nonneg hh0.le 3)) _
      _ = _ := by ring
  have hU : U≤146400*(P^4*Q)/h^3 := by
    unfold U
    exact (mul_le_mul hFront hInner (by positivity) (by positivity)).trans_eq (by ring)
  have hU0 : 0≤U := by unfold U; positivity
  have hOrd : U≤nativeThirdJetF P/h^3 := by
    have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (show 4≤5 by norm_num)) hQ0
    unfold nativeThirdJetF
    refine hU.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith only [hPow,mul_nonneg (pow_nonneg hP0 5) hQ0]
  refine ⟨hOrd,?_⟩
  have hU' : 4/h*U≤585600*(P^4*Q)/h^3 := by
    have hTimes := mul_le_mul_of_nonneg_left hU (show 0≤4/h by positivity)
    refine hTimes.trans ((le_of_eq (by simp only [div_eq_mul_inv,←inv_pow]; ring :
      4/h*(146400*(P^4*Q)/h^3)=585600*(P^4*Q)/h^4)).trans ?_)
    exact native_third_power_div_drop hh (by positivity) (by norm_num)
  have hZ' : z≤1400*(P^4*Q)/h^3 := by
    have hPP : P≤P^4 := by simpa only [pow_one] using pow_le_pow_right₀ hP (show 1≤4 by norm_num)
    exact hz.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPP hQ0) (by norm_num)) (by positivity))
  have he : 2*S*(4/h*U+z)≤1174000*(P^5*Q)/h^3 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hSP (by norm_num)) (add_le_add hU' hZ')
      (by positivity) (by positivity)).trans_eq (by ring)
  refine he.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  unfold nativeThirdJetF
  nlinarith only [mul_nonneg (pow_nonneg hP0 5) hQ0]

set_option maxHeartbeats 6500000 in
theorem native_third_mixed_envelope (P h a X S : ℝ) (hP : 1≤P) (hh : 1≤h)
    (ha : 0≤a) (ha₁ : a≤1) (hS : 0≤S) (hSX : S≤X) (hXP : X≤P) :
    let f := nativeThirdMixedF P h a
    let z := nativeThirdMixedZ P h
    let U := 2*X*S*(f+48*S*z)
    U≤nativeThirdJetF2 P/h ∧ 2*S*(4/h*U+z)≤nativeThirdJetF2 P/h^2 := by
  intro f z U
  let Q := nativeThirdJetQ P
  let C := nativeThirdJetC P
  let F := nativeThirdJetF P
  have hP0 : 0≤P := zero_le_one.trans hP
  have hX0 : 0≤X := hS.trans hSX
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hQ0 : 0≤Q := by unfold Q nativeThirdJetQ; positivity
  have hC0 : 0≤C := by unfold C nativeThirdJetC; positivity
  have hQF : Q≤F := native_third_q_le_f hP
  have hF0 : 0≤F := hQ0.trans hQF
  have hPF (k : ℕ) (hk : k≤6) : P^k≤F := (native_third_coeff_pow_mono hP hk).trans hQF
  have hPC : P*C≤F := by
    have hPow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (show 4≤5 by norm_num)) hQ0
    have he : P*C=200000*(P^4*Q) := by unfold C nativeThirdJetC Q; ring
    rw [he]
    unfold F nativeThirdJetF
    change 200000*(P^4*Q)≤2000000*P^5*Q
    nlinarith only [hPow,mul_nonneg (pow_nonneg hP0 5) hQ0]
  have haF : a*F≤F := mul_le_of_le_one_left hF0 ha₁
  have hf : f≤8400*F/h := by
    let A := 32*a*F+720*P*C+2880*P^3
    let B := 192*P*C+512*P^3+384*Q+3648*P^2
    have he : f=A/h^2+B/h := (native_third_mixed_sources P h a hh0.ne').1
    have hA : 0≤A := by unfold A; positivity
    rw [he]
    refine (add_le_add_right (native_third_power_div_drop hh hA (show 1≤2 by norm_num)) _).trans ?_
    rw [pow_one,←add_div]
    apply div_le_div_of_nonneg_right _ hh0.le
    unfold A B
    linarith only [haF,hPC,hPF 3 (by norm_num),hPF 2 (by norm_num),hQF,hF0]
  have hz : z≤2300*F/h^2 := by
    let A := 192*P*C+640*P^3
    let B := 72*P*C+144*P^3+144*Q+1056*P^2
    have he : z=A/h^3+B/h^2 := (native_third_mixed_sources P h a hh0.ne').2
    have hA : 0≤A := by unfold A; positivity
    rw [he]
    refine (add_le_add_right (native_third_power_div_drop hh hA (show 2≤3 by norm_num)) _).trans ?_
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold A B
    linarith only [hPC,hPF 3 (by norm_num),hPF 2 (by norm_num),hQF,hF0]
  have hSP := hSX.trans hXP
  have hz0 : 0≤z := by unfold z nativeThirdMixedZ nativeThirdJetQ nativeThirdJetC; positivity
  have hf0 : 0≤f := by unfold f nativeThirdMixedF nativeThirdJetQ nativeThirdJetC nativeThirdJetF; positivity
  have hInner : f+48*S*z≤118800*(P*F)/h := by
    have hZ := hz.trans (native_third_power_div_drop hh (show 0≤2300*F by positivity) (show 1≤2 by norm_num))
    rw [pow_one] at hZ
    have hMult := mul_le_mul (mul_le_mul_of_nonneg_left hSP (show (0:ℝ)≤48 by norm_num))
      hZ hz0 (by positivity : 0≤48*P)
    have hPF' : F≤P*F := le_mul_of_one_le_left hF0 hP
    calc
      _ ≤ 8400*F/h+(48*P)*(2300*F/h) := add_le_add hf hMult
      _ ≤ 8400*(P*F)/h+(48*P)*(2300*F/h) :=
        add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPF' (show 0≤(8400:ℝ) by norm_num)) hh0.le) _
      _ = _ := by ring
  have hFront : 2*X*S≤2*P^2 := by
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hXP hSP hS hP0) (by norm_num)
  have hU : U≤237600*(P^3*F)/h := by
    unfold U
    exact (mul_le_mul hFront hInner (by positivity) (by positivity)).trans_eq (by ring)
  have hU0 : 0≤U := by unfold U; positivity
  have hP34 : P^3≤P^4 := pow_le_pow_right₀ hP (by norm_num)
  have hM : U≤nativeThirdJetF2 P/h := by
    have hPow := mul_le_mul_of_nonneg_right hP34 hF0
    refine hU.trans (div_le_div_of_nonneg_right ?_ hh0.le)
    unfold nativeThirdJetF2
    change 237600*(P^3*F)≤2000000*P^4*F
    nlinarith only [hPow,mul_nonneg (pow_nonneg hP0 4) hF0]
  refine ⟨hM,?_⟩
  have hU' : 4/h*U≤950400*(P^3*F)/h^2 :=
    (mul_le_mul_of_nonneg_left hU (show 0≤4/h by positivity)).trans_eq
      (by simp only [div_eq_mul_inv,←inv_pow]; ring)
  have hF' : F≤P^3*F := le_mul_of_one_le_left hF0 (one_le_pow₀ hP)
  have hZ' : z≤2300*(P^3*F)/h^2 :=
    hz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF' (by norm_num)) (by positivity))
  have hH : 2*S*(4/h*U+z)≤1905400*(P^4*F)/h^2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hSP (by norm_num)) (add_le_add hU' hZ')
      (by positivity) (by positivity)).trans_eq (by ring)
  refine hH.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  unfold nativeThirdJetF2
  change 1905400*(P^4*F)≤2000000*P^4*F
  nlinarith only [mul_nonneg (pow_nonneg hP0 4) hF0]

#print axioms native_third_ordinary_envelope
#print axioms native_third_mixed_envelope
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


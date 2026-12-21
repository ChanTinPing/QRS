module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelNumerical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem degree_gate_signed_restricted_scale (P x ζ w s E₁ E₂ : ℝ)
    (hP : 1≤P) (hx : 1≤x) (hζ : 0≤ζ) (hζ' : ζ≤1)
    (hw : 0≤w) (hwζ : w≤2*ζ) (hs : 0≤s) (hsP : s≤P)
    (hE₁ : E₁≤10*P^5/x^3) (hE₂ : E₂≤10*P^4/x^3) :
    let h := x^2
    h*E₁+h*E₂+(h*ζ)*(E₁+s/h+(s^2/2)*((2+w)/h)+(2/h)*|s^2/2-s|)+|s-s^2/2| *w≤
      20*P^5*(ζ+1/x) := by
  intro h
  have hp : 0≤P := by linarith
  have hx' : 0<x := by linarith
  have hh : 0<h := by dsimp [h]; positivity
  have hPow (n : ℕ) (hn : n≤5) : P^n≤P^5 := by
    have heq : n+(5-n)=5 := by omega
    rw [←heq,pow_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
  have hSw : s^2≤P^2 := pow_le_pow_left₀ hs hsP 2
  have hAbs : |s^2/2-s|≤P^2/2+P := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0≤s^2/2 by positivity),abs_of_nonneg hs]
    exact add_le_add ((div_le_div_of_nonneg_right hSw (by norm_num : (0:ℝ)≤2))) hsP
  have hBw : 2+w≤4 := by linarith
  have hFirst : h*E₁≤10*P^5/x := by
    have H := mul_le_mul_of_nonneg_left hE₁ hh.le
    exact H.trans_eq (by dsimp [h]; field_simp [ne_of_gt hx']; ring)
  have hSecond : h*E₂≤10*P^5/x := by
    have H := mul_le_mul_of_nonneg_left hE₂ hh.le
    exact (H.trans_eq (show h*(10*P^4/x^3)=10*P^4/x from by dsimp [h]; field_simp [ne_of_gt hx']; ring)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPow 4 (by decide)) (by norm_num)) hx'.le)
  have hBias₁ : h*E₁≤10*P^5 := hFirst.trans ((div_le_iff₀ hx').mpr (le_mul_of_one_le_right (by positivity) hx))
  have hBias₂ : (s^2/2)*(2+w)≤2*P^2 :=
    (mul_le_mul (div_le_div_of_nonneg_right hSw (by norm_num : (0:ℝ)≤2)) hBw (by positivity) (by positivity)).trans_eq (by ring)
  have hBias₃ : 2*|s^2/2-s|≤P^2+2*P :=
    (mul_le_mul_of_nonneg_left hAbs (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hBias : (h*ζ)*(E₁+s/h+(s^2/2)*((2+w)/h)+(2/h)*|s^2/2-s|)≤ζ*(10*P^5+3*P^2+3*P) := by
    rw [show (h*ζ)*(E₁+s/h+(s^2/2)*((2+w)/h)+(2/h)*|s^2/2-s|)=
      ζ*(h*E₁+s+(s^2/2)*(2+w)+2*|s^2/2-s|) by field_simp [ne_of_gt hh]; ring]
    apply mul_le_mul_of_nonneg_left _ hζ
    linarith only [hBias₁,hsP,hBias₂,hBias₃]
  have hLast : |s-s^2/2| *w≤(P^2+2*P)*ζ := by
    rw [abs_sub_comm]
    exact (mul_le_mul hAbs hwζ hw (by positivity)).trans_eq (by ring)
  have hPb : P^2≤P^5 := hPow 2 (by decide)
  have hPa : P≤P^5 := by simpa only [pow_one] using hPow 1 (by decide)
  have hB1 := mul_le_mul_of_nonneg_right hPb hζ
  have hB2 := mul_le_mul_of_nonneg_right hPa hζ
  have hZ := mul_nonneg (show 0≤P^5 by positivity) hζ
  have H₁ := add_le_add hFirst hSecond
  have H₂ := add_le_add hBias hLast
  refine (show _≤_ from (le_of_eq (add_assoc _ _ _)).trans (add_le_add H₁ H₂)).trans ?_
  rw [show 20*P^5*(ζ+1/x)=20*P^5/x+20*(P^5*ζ) by ring]
  have HL : ζ*(10*P^5+3*P^2+3*P)+(P^2+2*P)*ζ≤20*(P^5*ζ) := by
    calc
      _ = 10*(P^5*ζ)+4*(P^2*ζ)+5*(P*ζ) := by ring
      _ ≤ 20*(P^5*ζ) := by linarith only [hB1,hB2,hZ]
  have HL' := add_le_add_left HL (20*P^5/x)
  convert HL' using 1; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

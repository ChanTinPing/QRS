module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelNumerical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem degree_gate_signed_covariance_scale (P x ζ s J G : ℝ)
    (hP : 1≤P) (hx : 1≤x) (hζ : 0≤ζ) (hs : 0≤s) (hsP : s≤P)
    (hJ : 0≤J) (hJ' : J≤5*P^4/x^2) (_hG : 0≤G) (hG' : G≤P*x^2) :
    let h := x^2
    let m := 2/x
    let n := P/h
    G*(J*(s*m+J)+s*m*J)+s^2*(m*((h*ζ)*m+h*n))≤
      47*P^9*(ζ+1/x) := by
  intro h m n
  have hp : 0≤P := by linarith
  have hx' : 0<x := by linarith
  have hhh : 0<h := by dsimp [h]; positivity
  have hm : 0≤m := by dsimp [m]; positivity
  have hn : 0≤n := by dsimp [n]; positivity
  have hsM : s*m≤P*m := mul_le_mul_of_nonneg_right hsP hm
  have hA : G*(J*(s*m+J)+s*m*J)≤P*x^2*
      ((5*P^4/h)*(P*m+5*P^4/h)+P*m*(5*P^4/h)) := by
    apply mul_le_mul hG'
    · exact add_le_add (mul_le_mul hJ' (add_le_add hsM hJ') (by positivity) (by positivity))
        (mul_le_mul hsM hJ' hJ (by positivity))
    · positivity
    · positivity
  have hB : s^2*(m*((h*ζ)*m+h*n))≤P^2*(m*((h*ζ)*m+h*n)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsP 2) (by positivity)
  have hA' : P*x^2*((5*P^4/h)*(P*m+5*P^4/h)+P*m*(5*P^4/h))=
       20*P^6/x+25*P^9/x^2 := by
    dsimp [h,m]
    field_simp [ne_of_gt hx']
    ring
  have hB' : P^2*(m*((h*ζ)*m+h*n))=4*P^2*ζ+2*P^3/x := by
    dsimp [h,m,n]
    field_simp [ne_of_gt hx']
    ring
  have hPa : P^6≤P^9 := by
    rw [show P^9=P^6*P^3 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
  have hPb : P^3≤P^9 := by
    rw [show P^9=P^3*P^6 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
  have hPc : P^2≤P^9 := by
    rw [show P^9=P^2*P^7 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
  have hX : 25*P^9/x^2≤25*P^9/x :=
    div_le_div_of_nonneg_left (by positivity) hx' (by nlinarith)
  have H := add_le_add (hA.trans_eq hA') (hB.trans_eq hB')
  refine H.trans ?_
  have H1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPa (show (0:ℝ)≤20 by norm_num)) hx'.le
  have H2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPb (show (0:ℝ)≤2 by norm_num)) hx'.le
  have H3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPc (show (0:ℝ)≤4 by norm_num)) hζ
  have H4 : 0≤P^9*ζ := mul_nonneg (by positivity) hζ
  linear_combination H1 + H2 + H3 + hX + 43 * H4

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

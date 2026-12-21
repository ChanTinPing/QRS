module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOneOperator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

theorem degree_gate_physical_one_numeric_budget (h P S R B D U : ℝ)
    (hh : 1≤h) (hP : 1≤P) (hS : 0≤S) (hSP : S≤P) (hR : 0≤R) (hRh : R≤2*h)
    (hB : 0≤B) (hBP : B≤P) (hD : 0≤D) (hU : 0≤U) (hUP : U≤P/h)
    (hSmall : 6*P^2*D+177*P^5/h≤1/2) :
    let α := (3*R*D+9)/h
    let β := 14*B/h
    let γ := 3*B*R/h
    let δ := 12*B/h
    let f := (9*R*U+6*B*R)/h
    let b := 6*B*R/h
    S*δ≤1/2 ∧ P*S*(α+2*β*S*γ)≤1/2 ∧ 2*P*S*(f+2*β*S*b)≤732*P^5 := by
  intro α β γ δ f b
  have hh₀ : 0<h := by linarith
  have hP₀ : 0≤P := by linarith
  have hOne : 1/h≤1 := (div_le_iff₀ hh₀).mpr (by simpa using hh)
  have hRatio : R/h≤2 := (div_le_iff₀ hh₀).mpr hRh
  have hα : α≤6*D+9/h := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (by norm_num : (0:ℝ)≤3)) hD
    rw [show α=3*(R/h)*D+9/h by dsimp [α]; ring]
    exact (add_le_add_right H (9/h)).trans_eq (by ring)
  have hβ : β≤14*P/h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBP (by norm_num)) hh₀.le
  have hγ : γ≤6*P := by
    have H := mul_le_mul (mul_le_mul_of_nonneg_left hBP (by norm_num : (0:ℝ)≤3)) hRatio
      (div_nonneg hR hh₀.le) (by positivity)
    exact (le_of_eq (by dsimp [γ]; ring)).trans (H.trans_eq (by ring))
  have hδ : δ≤12*P/h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBP (by norm_num)) hh₀.le
  have hb : b≤12*P := by
    have H := mul_le_mul (mul_le_mul_of_nonneg_left hBP (by norm_num : (0:ℝ)≤6)) hRatio
      (div_nonneg hR hh₀.le) (by positivity)
    exact (le_of_eq (by dsimp [b]; ring)).trans (H.trans_eq (by ring))
  have hU' : U≤P := hUP.trans (by
    rw [show P/h=P*(1/h) by ring]
    exact mul_le_of_le_one_right hP₀ hOne)
  have hf : f≤30*P := by
    have H := mul_le_mul (mul_le_mul_of_nonneg_left hRatio (by norm_num : (0:ℝ)≤9)) hU'
      hU (by positivity)
    rw [show f=9*(R/h)*U+b by dsimp [f,b]; ring]
    linarith only [H,hb]
  have hP23 : P^2≤P^5 := by
    rw [show P^5=P^2*P^3 by ring]
    exact le_mul_of_one_le_right (sq_nonneg P) (one_le_pow₀ hP)
  have hP35 : P^3≤P^5 := by
    rw [show P^5=P^3*P^2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP)
  refine ⟨?_,?_,?_⟩
  · have H := mul_le_mul hSP hδ (show 0≤δ by dsimp [δ]; positivity) hP₀
    have H' := div_le_div_of_nonneg_right
      (mul_le_mul (show (12:ℝ)≤177 by norm_num) hP23 (sq_nonneg P) (by norm_num)) hh₀.le
    exact (H.trans_eq (by ring)).trans (H'.trans (le_trans (le_add_of_nonneg_left (by positivity)) hSmall))
  · have H := mul_le_mul (mul_le_mul_of_nonneg_left hSP hP₀)
      (add_le_add hα (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hβ (show (0:ℝ)≤2 by norm_num)) hSP hS (by positivity))
        hγ (show 0≤γ by dsimp [γ]; positivity) (by positivity)))
      (show 0≤α+2*β*S*γ by dsimp [α,β,γ]; positivity) (by positivity)
    have H' : (9*P^2+168*P^5)/h≤177*P^5/h := div_le_div_of_nonneg_right
      ((add_le_add_right (mul_le_mul_of_nonneg_left hP23 (by norm_num : (0:ℝ)≤9)) _).trans_eq (by ring)) hh₀.le
    exact (H.trans_eq (by ring)).trans ((add_le_add_left H' _).trans hSmall)
  · have hβ' : β≤14*P := hβ.trans (by
      rw [show 14*P/h=14*P*(1/h) by ring]
      exact mul_le_of_le_one_right (by positivity) hOne)
    have H := mul_le_mul (mul_le_mul_of_nonneg_left hSP (by positivity : 0≤2*P))
      (add_le_add hf (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hβ' (show (0:ℝ)≤2 by norm_num)) hSP hS (by positivity))
        hb (show 0≤b by dsimp [b]; positivity) (by positivity)))
      (show 0≤f+2*β*S*b by dsimp [f,β,b]; positivity) (by positivity)
    have H' : 60*P^3+672*P^5≤732*P^5 :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hP35 (by norm_num : (0:ℝ)≤60)) _).trans_eq (by ring)
    exact (H.trans_eq (by ring)).trans H'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

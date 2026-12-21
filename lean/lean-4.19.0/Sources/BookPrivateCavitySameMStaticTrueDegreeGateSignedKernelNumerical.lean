module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalGramProfiles
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section

/-- A transparent majorant for the actual finite kernel errors.  Here
`x = √h`; all time, semigroup and normalized two-walk inputs have
been bounded by one number `P`. -/
theorem degree_gate_signed_kernel_scale (P x : ℝ) (hP : 1≤P) (hx : 1≤x) (s B : ℝ)
    (hs : 0≤s) (hsP : s≤P) (hB : 0≤B) (hBP : B≤P) :
    let h := x^2
    let m := 2/x
    let n := P/h
    let J := s*(B*s*n+B*((2/h)*(s+1)))
    let E₁ := s*(m*(B*s^2*n)+((2/h)*(s+1))*(B*s*m))
    let E₂ := s*(B*s*m*n+((2/h)*(s+1))*B*m)
    J≤5*P^4/h ∧ E₁≤10*P^5/x^3 ∧ E₂≤10*P^4/x^3 := by
  intro h m n J E₁ E₂
  have hP₀ : 0≤P := by linarith
  have hx₀ : 0<x := by linarith
  have hh : 0<h := by dsimp [h]; positivity
  have hm : 0≤m := by dsimp [m]; positivity
  have hn : 0≤n := by dsimp [n]; positivity
  have hBs : B*s≤P*P := mul_le_mul hBP hsP hs hP₀
  have hS1 : s+1≤2*P := by linarith
  have hJ : J≤P*(P*P*n+P*((2/h)*(2*P))) := by
    refine mul_le_mul hsP (add_le_add (mul_le_mul_of_nonneg_right hBs hn) ?_) (by positivity) hP₀
    exact mul_le_mul hBP (mul_le_mul_of_nonneg_left hS1 (by positivity)) (by positivity) hP₀
  have hE₁ : E₁≤P*(m*(P*P^2*n)+((2/h)*(2*P))*(P*P*m)) := by
    refine mul_le_mul hsP (add_le_add ?_ ?_) (by positivity) hP₀
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hBP (pow_le_pow_left₀ hs hsP 2) (sq_nonneg _) hP₀) hn) hm
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hS1 (by positivity))
        (mul_le_mul_of_nonneg_right hBs hm) (by positivity) (by positivity)
  have hE₂ : E₂≤P*(P*P*m*n+((2/h)*(2*P))*P*m) := by
    refine mul_le_mul hsP (add_le_add ?_ ?_) (by positivity) hP₀
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBs hm) hn
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hS1 (by positivity)) hBP hB (by positivity)) hm
  refine ⟨hJ.trans ?_,hE₁.trans ?_,hE₂.trans ?_⟩
  · apply (le_div_iff₀ hh).mpr
    dsimp [n]
    field_simp [ne_of_gt hh]
    nlinarith only [mul_nonneg (show 0≤P^3 by positivity) (show 0≤P-1 by linarith)]
  · apply (le_div_iff₀ (show 0<x^3 by positivity)).mpr
    rw [show (P*(m*(P*P^2*n)+((2/h)*(2*P))*(P*P*m)))*x^3=2*P^5+8*P^4 by
      dsimp [h,m,n]
      field_simp [ne_of_gt hx₀]
      ring]
    nlinarith only [mul_nonneg (show 0≤P^4 by positivity) (show 0≤P-1 by linarith)]
  · apply (le_div_iff₀ (show 0<x^3 by positivity)).mpr
    rw [show (P*(P*P*m*n+((2/h)*(2*P))*P*m))*x^3=2*P^4+8*P^3 by
      dsimp [h,m,n]
      field_simp [ne_of_gt hx₀]
      ring]
    nlinarith only [mul_nonneg (show 0≤P^3 by positivity) (show 0≤P-1 by linarith)]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

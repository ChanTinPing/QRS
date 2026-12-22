module

public import BookPrivateCavitySameMC4PhysicalCancellation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM

private theorem bias_Qcoefficient (D p : ℝ) (hD : 1≤D) (hp : 0≤p) (hp₁ : p≤1) :
    |D-4*p+1|≤D+5 := by
  rw [abs_le]
  constructor <;> linarith

private theorem bias_Vcoefficient (D p K : ℝ) (hD : 1≤D) (hp : 0≤p)
    (hp₁ : p≤1) (hK : D*p≤K) :
    |(9/2)*D*p-13*p^2-D+8*p-3/2|≤D+5*K+23 := by
  have hp₂ : p^2≤1 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp₁)]
  have hDp : 0≤D*p := mul_nonneg (by linarith) hp
  have hK₀ : 0≤K := hDp.trans hK
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg p]

private theorem bias_constant (D p K : ℝ) (hD : 1≤D) (hp : 0≤p)
    (hp₁ : p≤1) (hK : D*p≤K) :
    |D^3*p-D^2*p^2/2-6*D*p^3-(7/2)*D^2*p+12*D*p^2+D^2/2-4*D*p+D/2|
     ≤ (K+30)*D^2 := by
  have hD₀ : 0≤D := by linarith
  have hD₂ : D≤D^2 := by nlinarith [mul_nonneg hD₀ (sub_nonneg.mpr hD)]
  have hK₀ : 0≤K := (mul_nonneg hD₀ hp).trans hK
  have hp₂ : p^2≤1 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp₁)]
  have hp₃ : p^3≤1 := by
    have h := mul_le_mul_of_nonneg_right hp₂ hp
    nlinarith
  have ha : D^3*p≤K*D^2 := by nlinarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg D)]
  have hb : D^2*p^2≤D^2 := by nlinarith only [mul_le_mul_of_nonneg_left hp₂ (sq_nonneg D)]
  have hc : D*p^3≤D := by nlinarith only [mul_le_mul_of_nonneg_left hp₃ hD₀]
  have hd : D^2*p≤D^2 := by nlinarith only [mul_le_mul_of_nonneg_left hp₁ (sq_nonneg D)]
  have he : D*p^2≤D := by nlinarith only [mul_le_mul_of_nonneg_left hp₂ hD₀]
  have hf : D*p≤D := by nlinarith only [mul_le_mul_of_nonneg_left hp₁ hD₀]
  have h₁ : 0≤D^3*p := by positivity
  have h₂ : 0≤D^2*p^2 := by positivity
  have h₃ : 0≤D*p^3 := by positivity
  have h₄ : 0≤D^2*p := by positivity
  have h₅ : 0≤D*p^2 := by positivity
  have h₆ : 0≤D*p := by positivity
  have h₇ : 0≤K*D^2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [ha,hb,hc,hd,he,hf,hD₂,hD₀,sq_nonneg D,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

set_option maxHeartbeats 1000000 in
theorem c4StaticBias_abs_bound (n p D V Q R K : ℝ)
    (hn : 0≤n) (hD : 1≤D) (hp : 0≤p) (hp₁ : p≤1) (hK : D*p≤K) (hV : 0≤V) :
    |c4StaticBias n p D V Q R| ≤
      (D+5)*|Q|+|R|+(D+5*K+23)*V+n*(K+30)*D^2 := by
  unfold c4StaticBias
  calc
    _ ≤ |(D-4*p+1)*Q-R|+|((9/2)*D*p-13*p^2-D+8*p-3/2)*V|
        +|n*(D^3*p-D^2*p^2/2-6*D*p^3-(7/2)*D^2*p+12*D*p^2+D^2/2-4*D*p+D/2)| := by
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |(D-4*p+1)*Q|+|R|+|((9/2)*D*p-13*p^2-D+8*p-3/2)*V|
        +|n*(D^3*p-D^2*p^2/2-6*D*p^3-(7/2)*D^2*p+12*D*p^2+D^2/2-4*D*p+D/2)| := by
      have hsub : |(D-4*p+1)*Q-R| ≤ |(D-4*p+1)*Q|+|R| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((D-4*p+1)*Q) (-R)
      exact add_le_add_left (add_le_add_left hsub _) _
    _ ≤ _ := by
      simp only [abs_mul,abs_of_nonneg hn,abs_of_nonneg hV]
      have hQ := mul_le_mul_of_nonneg_right (bias_Qcoefficient D p hD hp hp₁) (abs_nonneg Q)
      have hV' := mul_le_mul_of_nonneg_right (bias_Vcoefficient D p K hD hp hp₁ hK) hV
      have hC := mul_le_mul_of_nonneg_left (bias_constant D p K hD hp hp₁ hK) hn
      nlinarith only [hQ,hV',hC]

end JSP960.BookPrivateCavity.SameM

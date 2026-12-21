module

public import BookSingleSurvivalFirstNormalization
@[expose] public section

/-! # From the physical cavity rate to the terminal density scale -/
namespace JSP960.BookSingleSurvival.CavityNormalization
open JSP960.BookPrivateCavity
noncomputable section

/-- The splice has exactly the expected product density: the
residual deficit is at most (k(2ε+(1+2D)^{-1})) relative to the
nominal half-power book mass. -/
theorem terminal_rate_calibration
    (D eps p : ℝ) (k n : ℕ) (hD : 0 ≤ D) (he : 0 ≤ eps)
    (hp : 0 ≤ p) (hpsi : p^2=(1:ℝ)/(2*(n:ℝ))) (hn : 0 < n)
    (hSmall : (k:ℝ)*(2*eps+(1+2*D)⁻¹) ≤ 1)
    (hC : 2*eps+(1+2*D)⁻¹ ≤ 1) :
    (1-(k:ℝ)*(2*eps+(1+2*D)⁻¹))*(((n-2).choose k:ℕ):ℝ)*p^(2*k) ≤
      (((1-eps)*benchmark D 1)^(2*k))*(D^k/(k.factorial:ℝ)) := by
  let e := 2*eps+(1+2*D)⁻¹
  let eta := (1+2*D)⁻¹
  have hE : 0 ≤ e := by unfold e; positivity
  have heta : 0 ≤ eta := by unfold eta; positivity
  have hSide : 0 < 1+2*D := by positivity
  have ht : 0 ≤ (1:ℝ) := by norm_num
  have hb := benchmark_sq hD ht
  have hDq : D*benchmark D 1^2 = (1-eta)/2 := by
    rw [hb]
    unfold eta
    field_simp
    ring
  have hEta : 0 ≤ 1-eta := by
    change 2*eps+eta ≤ 1 at hC
    linarith
  have hSquare : 1-2*eps ≤ (1-eps)^2 := by nlinarith only [sq_nonneg eps]
  have hBase : (1-e)/2 ≤ (((1-eps)*benchmark D 1)^2)*D := by
    rw [mul_pow, mul_assoc, mul_comm (benchmark D 1^2) D,hDq]
    calc
      _ ≤ (1-2*eps)*((1-eta)/2) := by
        dsimp [e]
        nlinarith only [mul_nonneg he heta]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSquare (by positivity)
  have hPow := pow_le_pow_left₀ (by dsimp [e]; linarith : 0 ≤ (1-e)/2) hBase k
  have hBern := one_add_mul_le_pow (by dsimp [e]; linarith : -2 ≤ -e) k
  have hBern' : 1-(k:ℝ)*e ≤ (1-e)^k := by simpa only [mul_neg,sub_eq_add_neg] using hBern
  have hK : 0 ≤ 1-(k:ℝ)*e := by dsimp [e]; linarith
  have hCSize : (((n-2:ℕ):ℝ)*p^2) ≤ (1:ℝ)/2 := by
    rw [hpsi]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hNN : ((n-2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 2
    rw [mul_one_div]
    exact (div_le_div_of_nonneg_right hNN (by positivity)).trans_eq (by field_simp)
  let f : ℝ := (k.factorial:ℝ)
  have hM : (((n-2).choose k:ℕ):ℝ)*p^(2*k) ≤ ((1:ℝ)/2)^k/f := by
    have hh := mul_le_mul_of_nonneg_right (MarkedAverage.choose_real_upper (n-2) k)
      (show 0 ≤ p^(2*k) by positivity)
    refine hh.trans ?_
    rw [pow_mul p,show ((n-2:ℕ):ℝ)^k/f*(p^2)^k = (((n-2:ℕ):ℝ)*p^2)^k/f by rw [mul_pow]; ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCSize k) (by unfold f; positivity)
  calc
    _ = (1-(k:ℝ)*e)*((((n-2).choose k:ℕ):ℝ)*p^(2*k)) := by unfold e; ring
    _ ≤ (1-(k:ℝ)*e)*(((1:ℝ)/2)^k/f) := mul_le_mul_of_nonneg_left hM hK
    _ ≤ (1-e)^k*(((1:ℝ)/2)^k/f) :=
      mul_le_mul_of_nonneg_right hBern' (by unfold f; positivity)
    _ = ((1-e)/2)^k/f := by
      rw [←mul_div_assoc,←mul_pow]
      congr 2
      ring
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_right hPow (show 0 ≤ f by unfold f; positivity)
      simpa only [mul_pow,pow_mul,mul_div_assoc] using hh

end
end JSP960.BookSingleSurvival.CavityNormalization


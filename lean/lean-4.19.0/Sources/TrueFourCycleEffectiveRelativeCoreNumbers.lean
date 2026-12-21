module

public import TrueFourCycleEffectiveRelativeCoreBoundedBootstrap
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

theorem effective_core_polynomial_absorption {X h R j δ : ℝ}
    (hX : 1≤X) (hh : 0<h) (hR : 0≤R) (hRX : R≤X)
    (hj : 0≤j) (hjX : j≤X) (hδ : 0≤δ)
    (hTiny : X^5/h≤1/10^12)
    (hWeight : X^2*δ≤1/1000) :
    let τ := 1/(10000*X^2)
    let B := 192*R/h
    0<τ ∧ τ≤1/8 ∧ B≤1/8 ∧ 8*R/h≤1/4 ∧
    X*R*20*(j/h+δ+2*τ)≤1/2 ∧
    max (4*B) (2*(X*R*20)*(j/h+8*B))<τ ∧
    2*(X*R*20)*(j/h+8*B)≤61480*X^3/h := by
  intro τ B
  have hx : 0<X := zero_lt_one.trans_le hX
  have hx₂ : 1≤X^2 := by nlinarith only [hX,sq_nonneg (X-1)]
  have hx_p (k : ℕ) (hk : k≤5) : X^k/h≤X^5/h :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hX hk) hh.le
  have hsmall (k : ℕ) (hk : k≤5) : X^k/h≤1/10^12 := (hx_p k hk).trans hTiny
  have hτ : 0<τ := by unfold τ; positivity
  have hτ₀ : τ≤1/8 := by
    unfold τ
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hx₂]
  have hR₀ : R/h≤X/h := div_le_div_of_nonneg_right hRX hh.le
  have hR₁ : R/h≤1/10^12 := hR₀.trans (by simpa only [pow_one] using hsmall 1 (by norm_num))
  have hQ : X*R≤X^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hRX hx.le
  have hRow : j/h+8*B≤1537*X/h := by
    have H := div_le_div_of_nonneg_right hjX hh.le
    dsimp [B]
    have H₂ := mul_le_mul_of_nonneg_left hR₀ (show (0:ℝ)≤192 by norm_num)
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [H,H₂]
  have hBound : 2*(X*R*20)*(j/h+8*B)≤61480*X^3/h := by
    calc
      _ ≤ 2*(X^2*20)*(1537*X/h) := by
        have h₁ : X*R*20≤X^2*20 := mul_le_mul_of_nonneg_right hQ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hRow (by positivity) (by positivity)
      _ = _ := by ring
  have hSmallBound : 61480*X^3/h<τ := by
    unfold τ
    apply (lt_div_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left hTiny (show (0:ℝ)≤614800000 by norm_num)
    nlinarith only [H,show 61480*X^3/h*(10000*X^2)=614800000*(X^5/h) by ring]
  have hSmallB : 4*B<τ := by
    have hX3 : X/h≤X^3/h := by
      apply div_le_div_of_nonneg_right _ hh.le
      simpa using pow_le_pow_right₀ hX (show (1:ℕ)≤3 by norm_num)
    calc
      _ ≤ 768*(X/h) := by
        have H := mul_le_mul_of_nonneg_left hR₀ (show (0:ℝ)≤768 by norm_num)
        dsimp [B]
        rw [mul_div_assoc]
        linarith only [H]
      _ ≤ 61480*X^3/h := by
        have H := mul_le_mul_of_nonneg_left hX3 (show (0:ℝ)≤768 by norm_num)
        have HH : 0≤X^3/h := by positivity
        rw [mul_div_assoc]
        linarith only [H,HH]
      _ < _ := hSmallBound
  have hTerm : X^2*(j/h)≤1/10^12 := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hjX hh.le) (by positivity)).trans ?_
    convert hsmall 3 (by norm_num) using 1
    ring
  have hτTerm : X^2*τ=1/10000 := by
    unfold τ
    field_simp
    ring
  have hAbs : X*R*20*(j/h+δ+2*τ)≤1/2 := by
    calc
      _ ≤ X^2*20*(j/h+δ+2*τ) := by gcongr
      _ ≤ _ := by nlinarith only [hTerm,hWeight,hτTerm]
  exact ⟨hτ,hτ₀,by dsimp [B]; linarith only [hR₁,show 192*R/h=192*(R/h) by ring],
    by linarith only [hR₁,show 8*R/h=8*(R/h) by ring],hAbs,
    max_lt hSmallB (hBound.trans_lt hSmallBound),hBound⟩

#print axioms effective_core_polynomial_absorption
end
end JSP960.TrueFourCycle

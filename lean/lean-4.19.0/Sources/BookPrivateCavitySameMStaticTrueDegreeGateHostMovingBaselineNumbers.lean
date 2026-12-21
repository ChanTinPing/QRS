module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedBaselineNative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set
noncomputable section

/-- Scale sharp enough for the moving codegree strip: the cavity loss is
linear in the *current* row defect, not the defect at final cutoff. -/
theorem degree_gate_moving_baseline_numbers {h R P B δ X ζ : ℝ}
    (hh : 0<h) (hR : 0≤R) (hP : 0≤P) (hB : 0≤B) (hδ : 0≤δ)
    (hX : 1≤X) (hRX : R≤X) (hPX : P≤X) (hBX : B≤2) (hδζ : δ≤ζ)
    (hinv : 1/h≤ζ) (hsmall : 3200*X^2*(1000*X^3*ζ)≤1) :
    let r := 1000*X^3*ζ
    let η := degreeGateCavityError h R r δ B P
    let ρ := 8*R/h
    0<r ∧ r≤1/4 ∧ 0≤η ∧ η≤r/2 ∧ η<r ∧ 2*η+6*ρ≤1/2 := by
  intro r η ρ
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hz : 0<ζ := (one_div_pos.mpr hh).trans_le hinv
  have hr : 0<r := by dsimp [r]; positivity
  have hX2 : 1≤X^2 := by nlinarith [sq_nonneg (X-1)]
  have hX3 : X≤X^3 := by nlinarith [mul_nonneg hX0.le (sub_nonneg.mpr hX2)]
  change 3200*X^2*r≤1 at hsmall
  have hr0 : r≤1/4 := by
    have hm : 3200*r≤3200*X^2*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    nlinarith [hm]
  have hρ : ρ≤8*X*ζ := by
    dsimp [ρ]
    rw [div_eq_mul_inv,←one_div]
    gcongr
  have hρr : ρ≤r/100 := by
    refine hρ.trans ?_
    dsimp [r]
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hX3)]
  have hρ0 : 0≤ρ := div_nonneg (by positivity) hh.le
  have hη0 : 0≤η := by unfold η degreeGateCavityError; positivity
  have hQ : P*R*(δ+B*(3*ρ+400*r^2)+96/h)≤
      X^2*(ζ+2*(3*(8*X*ζ)+400*r^2)+96*ζ) := by
    have hInv : 96/h≤96*ζ := by rw [div_eq_mul_inv,←one_div]; gcongr
    have hPR : P*R≤X^2 := by rw [pow_two]; exact mul_le_mul hPX hRX hR hX0.le
    exact mul_le_mul hPR (by gcongr) (by positivity) (by positivity)
  have hq : 800*X^2*r^2≤r/4 := by
    have := mul_le_mul_of_nonneg_right hsmall hr.le
    nlinarith
  have hlin : X^2*(ζ+2*(3*(8*X*ζ))+96*ζ)+8*X*ζ≤r/4 := by
    have h23 : X^2≤X^3 := by
      have := mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hX)
      nlinarith
    dsimp [r]
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr h23),mul_nonneg hz.le (sub_nonneg.mpr hX3),
      mul_nonneg hz.le (pow_nonneg hX0.le 3)]
  have hη : η≤r/2 := by
    change P*R*(δ+B*(3*ρ+400*r^2)+96/h)+ρ ≤ r/2
    linarith [show X^2*(ζ+2*(3*(8*X*ζ)+400*r^2)+96*ζ) =
      X^2*(ζ+2*(3*(8*X*ζ))+96*ζ)+800*X^2*r^2 by ring]
  exact ⟨hr,hr0,hη0,hη,by linarith,by linarith⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

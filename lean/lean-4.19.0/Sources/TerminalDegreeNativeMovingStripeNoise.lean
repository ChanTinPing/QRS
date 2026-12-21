module

public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

/-! A numerical specialization of the true moving-stripe bounds to
the deterministic physical jump estimates. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

private theorem native_moving_noise_numeric (X R h δ : ℝ)
    (hX : 1≤X) (hR : 0≤R) (hRX : R≤X) (hh : 0<h) (hInv : 1/h≤δ)
    (hSmall : 10000000000000000*X^15*δ≤1/2) :
    let D := 2200*X^3*δ
    let P := 300*X^3
    P≤h ∧ X*R*(4*D+6/h+192*R/h)≤1/2 ∧ 6*P^2*D+177*P^5/h≤1/2 := by
  intro D P
  have hX0 : 0≤X := zero_le_one.trans hX
  have hδ : 0≤δ := (one_div_pos.mpr hh).le.trans hInv
  let Y := X^15*δ
  have hY : 0≤Y := mul_nonneg (pow_nonneg hX0 _) hδ
  have hU (k : ℕ) (hk : k≤15) : X^k*δ≤Y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hk) hδ
  have hMul (k s : ℕ) (hk : k≤s) : X^k*δ≤X^s*δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hk) hδ
  have hSmall' : 10000000000000000*Y≤1/2 := by unfold Y; linarith only [hSmall]
  have hP' : P/h≤1 := by
    have h := (mul_le_mul_of_nonneg_left hInv (show 0≤P by unfold P; positivity))
    rw [mul_one_div] at h
    have h' := mul_le_mul_of_nonneg_left (hU 3 (by norm_num)) (show (0:ℝ)≤300 by norm_num)
    unfold P at h ⊢
    nlinarith only [h,h',hSmall',hY]
  have hP : P≤h := by simpa only [one_mul] using (div_le_iff₀ hh).mp hP'
  have hD0 : 0≤D := by unfold D; positivity
  have h6 : 6/h≤6*(X^3*δ) := by
    rw [←mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (hInv.trans (by simpa only [pow_zero,one_mul] using hMul 0 3 (by norm_num))) (by norm_num)
  have h192 : 192*R/h≤192*(X^3*δ) := by
    rw [mul_div_assoc,←mul_one_div R h]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (mul_le_mul hRX hInv (one_div_pos.mpr hh).le hX0).trans
      (by simpa only [pow_one] using hMul 1 3 (by norm_num))
  have hInner : 4*D+6/h+192*R/h≤8998*(X^3*δ) := by unfold D; linarith only [h6,h192]
  have hOuter : X*R≤X^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hRX hX0
  have hLeft : X*R*(4*D+6/h+192*R/h)≤1/2 := by
    have hT := mul_le_mul hOuter hInner
      (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity)) (sq_nonneg X)
    have hY' := mul_le_mul_of_nonneg_left (hU 5 (by norm_num)) (show (0:ℝ)≤8998 by norm_num)
    nlinarith only [hT,hY',hSmall',hY]
  have hL : 6*P^2*D≤1188000000*Y := by
    unfold P D
    calc
      _ = 1188000000*(X^9*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hU 9 (by norm_num)) (by norm_num)
  have hR' : 177*P^5/h≤430110000000000*Y := by
    have h := mul_le_mul_of_nonneg_left hInv (show (0:ℝ)≤177*P^5 by unfold P; positivity)
    rw [mul_one_div] at h
    exact h.trans_eq (by unfold P Y; ring)
  exact ⟨hP,hLeft,by linarith only [hL,hR',hSmall',hY]⟩

set_option maxHeartbeats 5200000 in
theorem native_moving_stripe_noise_feasible (v : ℝ) (hv : 0<v) (hκ : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ i≤lowerCommonSteps n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let R := degreeGateNormHorizon h
      let δ := nativeDegreeMovingStripe n i
      let D := 2200*X^3*δ
      let P := 300*X^3
      P≤h ∧ X*R*(4*D+6/h+192*R/h)≤1/2 ∧ 6*P^2*D+177*P^5/h≤1/2 ∧
      Real.exp 1*(732*P^5+3)≤(n:ℝ)^(16*v) := by
  let C : ℝ := Real.exp 1*(732*300^5+3)
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have h15 : v*(15:ℕ)<canonicalBFLGamma := by push_cast; linarith only [hκ,hΓ]
  have hGrow := ((tendsto_rpow_atTop hv).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [native_moving_stripe_jet_feasible v hv hκ,hGrow,
    native_moving_stripe_uniform_small v 10000000000000000 (1/2) 15 (by norm_num) (by norm_num) h15,
    eventually_ge_atTop (12:ℕ)] with n hI hGrow hS hn
  intro i hi X h R δ D P
  obtain ⟨hh,hX,hiδ,_,_,hRX,_,_,_⟩ := hI i hi
  have hh' : 0<h := zero_lt_one.trans_le hh
  have hX0 : 0≤X := zero_le_one.trans hX
  have hR : 0≤R := (degree_gate_normal_horizon_pos h hh').le
  have hB := hS i hi
  change 10000000000000000*X^15*(δ+1/√h)≤1/2 at hB
  have hB' : 10000000000000000*X^15*δ≤1/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0≤1/√h by positivity))
      (by positivity)).trans hB
  obtain ⟨h1,h2,h3⟩ := native_moving_noise_numeric X R h δ hX hR hRX hh' hiδ hB'
  refine ⟨h1,h2,h3,?_⟩
  have hX15 : 1≤X^15 := one_le_pow₀ hX
  have hE : Real.exp 1*(732*P^5+3)≤C*X^15 := by
    unfold C P
    have h := mul_le_mul_of_nonneg_left hX15 (show (0:ℝ)≤3 by norm_num)
    have h' : 732*(300*X^3)^5+3≤(732*300^5+3)*X^15 := by nlinarith only [h]
    exact (mul_le_mul_of_nonneg_left h' (Real.exp_nonneg 1)).trans_eq (by ring)
  have hCX : C≤X := hGrow
  have hx0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine hE.trans ((mul_le_mul_of_nonneg_right hCX (pow_nonneg hX0 _)).trans_eq ?_)
  unfold X
  rw [←Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0]
  congr 1
  push_cast
  ring

#print axioms native_moving_stripe_noise_feasible
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


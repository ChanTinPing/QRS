module

-- Source draft: retain the cheaper first-excess exponent while reusing the shared scalar envelope.
public import TrueFourCycleAdjacentOneExcessNative
public import TrueFourCycleHigherOffActualCappedScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology
noncomputable section

theorem adjacent_first_excess_profile_rate {n d eta p : ℝ} (r J : ℕ)
    (hn : 1≤n) (hd : 0<d) (hp : 0≤p)
    (hr : r≤16) (hJ : J≤8) (he : 0≤eta ∧ eta≤1/100)
    (hRat : n*p^2≤2*d) (hLog : Real.log (1+2*d)≤(3/10000000000:ℝ)*Real.log n)
    (hAbs : higherOffFixedProfileConstant*n^(1+(27/250:ℝ)+1/1000000)≤n^(113/100:ℝ)) :
    let α := (2*23*(J:ℝ))*((1+eta)^2*timeBudget d)
    let β := (1+2*d)^(4*23:ℕ)
    let R : ℝ := (r:ℝ)+1+1
    let N : ℝ := 27^3*n*J
    let A₀ : ℝ := 2*n*27^23*R^23*2^26
    (β*p^(r+1+2)*A₀)*(R^26*((26:ℕ).factorial:ℝ)*Real.exp 1*
      Real.exp (Real.exp 1*(N*p^2*α)))≤n^(113/100:ℝ)*p^(r+3) := by
  intro α β R N A₀
  have hn0 : 0<n := by linarith
  have hl : 0≤Real.log n := Real.log_nonneg hn
  have he3 : Real.exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hJ' : (J:ℝ)≤8 := by exact_mod_cast hJ
  have hr' : (r:ℝ)≤16 := by exact_mod_cast hr
  have hR : R≤19 := by dsimp [R]; linarith
  have hExp : Real.exp (Real.exp 1*(N*p^2*α))≤n^(27/250:ℝ) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log n)]
    apply Real.exp_le_exp.mpr
    exact higher_off_series_exponent_bound hl hd hp hn0.le (by norm_num) ⟨by positivity,hJ'⟩
      he hRat hLog he3
  have hβ : β≤n^(1/1000000:ℝ) := by
    rw [Real.rpow_def_of_pos hn0,mul_comm (Real.log n)]
    exact higher_off_series_beta_bound 23 hl hd (by decide) hLog
  have hA : A₀≤2*n*27^23*19^23*2^26 := by
    dsimp [A₀]
    gcongr
  have hRpow : R^26≤(19:ℝ)^26 := pow_le_pow_left₀ (by dsimp [R]; positivity) hR _
  have hf : A₀*(R^26*((26:ℕ).factorial:ℝ)*Real.exp 1)≤higherOffFixedProfileConstant*n := by
    unfold higherOffFixedProfileConstant
    calc
      _ ≤ (2*n*27^23*19^23*2^26)*
          ((19:ℝ)^26*((26:ℕ).factorial:ℝ)*3) := by
        gcongr
      _ = n*((2:ℝ)*27^23*19^23*2^26*19^26*((26:ℕ).factorial:ℝ)*3) := by ring
      _ ≤ _ := by
        rw [mul_comm n]
        apply mul_le_mul_of_nonneg_right _ hn0.le
        have hConst : (2:ℝ)*27^23*19^23*2^26*19^26 ≤ 3*27^46*19^46*2^51*19^51 := by
          norm_num
        have hFact : ((26:ℕ).factorial:ℝ) ≤ ((51:ℕ).factorial:ℝ) := by
          exact_mod_cast Nat.factorial_le (show (26:ℕ)≤51 by decide)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hConst hFact (by positivity) (by positivity)) (by norm_num)
  have hConst : 0≤higherOffFixedProfileConstant := by
    unfold higherOffFixedProfileConstant
    positivity
  have hConstN : 0≤higherOffFixedProfileConstant*n := mul_nonneg hConst hn0.le
  have hConstNExp : 0≤higherOffFixedProfileConstant*n*n^(27/250:ℝ) :=
    mul_nonneg hConstN (Real.rpow_nonneg hn0.le _)
  have hp4 : p^(r+1+2)=p^(r+3) := by congr 1
  have regroup (B P A R F E Z : ℝ) :
      (B*P*A)*(R*F*E*Z) = (A*(R*F*E)*Z*B)*P := by ring
  rw [hp4]
  calc
    _ = (A₀*(R^26*((26:ℕ).factorial:ℝ)*Real.exp 1)*
      Real.exp (Real.exp 1*(N*p^2*α))*β)*p^(r+3) := regroup _ _ _ _ _ _ _
    _ ≤ ((higherOffFixedProfileConstant*n)*n^(27/250:ℝ)*n^(1/1000000:ℝ))*p^(r+3) := by
      gcongr
    _ = (higherOffFixedProfileConstant*n^(1+(27/250:ℝ)+1/1000000))*p^(r+3) := by
      rw [Real.rpow_add hn0,Real.rpow_add hn0,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbs (by positivity)

#print axioms adjacent_first_excess_profile_rate
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleCappedMixedRate
@[expose] public section

/-! The post-spread padded density may differ from the actual cut
density used in the clock calibration. A bounded twofold change in
expected row degree changes only the fixed power in the marked series. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass

theorem stamped_padded_rate_polynomial
    {n p d eta : ℝ} (hD : n*p^2 ≤ 2*d) (hd : 2 ≤ d) (hEta : 0 ≤ eta) (hEta1 : eta ≤ 1)
    (c j J : ℕ) :
    let α := ((2*(c*j)*J:ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let N := (27^3:ℝ)*n*J
    let B := 4*(c*j)
    let K := (24*27^3 : ℝ)*c*j*(J:ℝ)^2
    (1+2*d)^B*Real.exp (Real.exp 1*(N*p^2*α)) ≤
      (3:ℝ)^B*d^((B:ℝ)+Real.exp 1*K) := by
  dsimp only
  let α := ((2*(c*j)*J:ℕ):ℝ)*((1+eta)^2*timeBudget d)
  let N := (27^3:ℝ)*n*J
  let B := 4*(c*j)
  let K := (24*27^3 : ℝ)*c*j*(J:ℝ)^2
  change (1+2*d)^B*Real.exp (Real.exp 1*(N*p^2*α)) ≤
    (3:ℝ)^B*d^((B:ℝ)+Real.exp 1*K)
  have hp : 0 < d := by linarith
  have hEtaSq : (1+eta)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1+eta)
      (by linarith : 1+eta ≤ 2) 2
    norm_num at h ⊢
    exact h
  have hProd : N*p^2*α ≤ K*Real.log d := by
    have hEq : N*p^2*α =
        ((27^3:ℝ)*c*j*(J:ℝ)^2)*((1+eta)^2*Real.log (1+2*d))*((n*p^2)/d) := by
      dsimp [N,α,timeBudget]
      push_cast
      field_simp [hp.ne']
      ring
    have hRel : n*p^2/d ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    rw [hEq]
    apply (mul_le_mul_of_nonneg_left hRel (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))))).trans
    have h := mul_le_mul hEtaSq (log_one_add_twice_le_three_log hd)
      (Real.log_nonneg (by linarith)) (by norm_num : (0:ℝ) ≤ 4)
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ ((27^3:ℝ)*c*j*(J:ℝ)^2) by positivity)
    have hh₂ := mul_le_mul_of_nonneg_right hh (by norm_num : 0 ≤ (2:ℝ))
    exact hh₂.trans_eq (by dsimp [K]; ring)
  have hPow : (1+2*d)^B ≤ (3*d)^B :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hExp : Real.exp (Real.exp 1*(N*p^2*α)) ≤ d^(Real.exp 1*K) := by
    rw [Real.rpow_def_of_pos hp]
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left hProd (Real.exp_pos 1).le
      linarith only [h,show Real.exp 1*(K*Real.log d) = Real.log d*(Real.exp 1*K) by ring])
  calc
    _ ≤ (3*d)^B*d^(Real.exp 1*K) :=
      mul_le_mul hPow hExp (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow,mul_assoc,← Real.rpow_natCast d B,← Real.rpow_add hp]

end JSP960.TrueFourCycle

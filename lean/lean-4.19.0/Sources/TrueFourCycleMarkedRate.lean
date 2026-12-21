module

public import TrueFourCycleGuardedMarkedSeries
@[expose] public section

/-! Deterministic scale of the annealed marked excess bound. The
rank/time factor turns into a fixed power of the genuine cavity
degree; at exactly two extra edges this leaves a factor p^5. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass
open scoped BigOperators

theorem log_one_add_twice_le_three_log {d : ℝ} (hd : 2 ≤ d) :
    Real.log (1+2*d) ≤ 3*Real.log d := by
  have h0 : 0 < d := by linarith
  have h2 : 4 ≤ d^2 := by nlinarith [sq_nonneg (d-2)]
  have h3 : 4*d ≤ d^3 := by
    have h := mul_le_mul_of_nonneg_right h2 h0.le
    nlinarith
  have hp : 1+2*d ≤ d^3 := by linarith
  calc
    _ ≤ Real.log (d^3) := Real.log_le_log (by positivity) hp
    _ = _ := by rw [Real.log_pow]; norm_num

theorem stamped_rate_polynomial
    {n p d eta : ℝ} (hD : d = n*p^2) (hd : 2 ≤ d) (hEta : 0 ≤ eta) (hEta1 : eta ≤ 1)
    (c j J : ℕ) :
    let α := ((2*(c*j)*J:ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let N := (27^3:ℝ)*n*J
    let B := 4*(c*j)
    let K := (12*27^3 : ℝ)*c*j*(J:ℝ)^2
    (1+2*d)^B*Real.exp (Real.exp 1*(N*p^2*α)) ≤
      (3:ℝ)^B*d^((B:ℝ)+Real.exp 1*K) := by
  dsimp only
  let α := ((2*(c*j)*J:ℕ):ℝ)*((1+eta)^2*timeBudget d)
  let N := (27^3:ℝ)*n*J
  let B := 4*(c*j)
  let K := (12*27^3 : ℝ)*c*j*(J:ℝ)^2
  change (1+2*d)^B*Real.exp (Real.exp 1*(N*p^2*α)) ≤
    (3:ℝ)^B*d^((B:ℝ)+Real.exp 1*K)
  have hp : 0 < d := by linarith
  have hEtaSq : (1+eta)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1+eta)
      (by linarith : 1+eta ≤ 2) 2
    norm_num at h ⊢
    exact h
  have hProd : N*p^2*α ≤ K*Real.log d := by
    have hEq : N*p^2*α = ((27^3:ℝ)*c*j*(J:ℝ)^2)*((1+eta)^2*Real.log (1+2*d)) := by
      dsimp [N,α,timeBudget]
      push_cast
      rw [show (27^3:ℝ)*n*J*p^2 = (27^3:ℝ)*d*J by rw [hD]; ring]
      field_simp [hp.ne']
      ring
    rw [hEq]
    have h := mul_le_mul hEtaSq (log_one_add_twice_le_three_log hd)
      (Real.log_nonneg (by linarith)) (by norm_num : (0:ℝ) ≤ 4)
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ ((27^3:ℝ)*c*j*(J:ℝ)^2) by positivity)
    exact hh.trans_eq (by dsimp [K]; ring)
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

theorem two_extra_prefix_density_power {n ε K : ℝ} (hn : 0 < n) :
    n^3*(n^(-(1/2:ℝ)+ε))^5*(n^(2*ε))^K = n^(1/2+(5+2*K)*ε) := by
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_mul hn.le,
    ← Real.rpow_add hn,← Real.rpow_add hn]
  congr 1
  push_cast
  ring

theorem two_extra_prefix_density_strict_power {n ε K : ℝ}
    (hn : 1 ≤ n) (hε : ε*(5+2*K) ≤ 1/4) :
    n^3*(n^(-(1/2:ℝ)+ε))^5*(n^(2*ε))^K ≤ n^(3/4:ℝ) := by
  rw [two_extra_prefix_density_power (show 0 < n by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hn
  have hComm : (5+2*K)*ε = ε*(5+2*K) := by ring
  linarith only [hε,hComm]

end JSP960.TrueFourCycle


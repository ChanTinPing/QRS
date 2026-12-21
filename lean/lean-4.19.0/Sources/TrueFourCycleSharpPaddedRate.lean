module

public import TrueFourCyclePaddedRemainderRate
public import BookJointSurvivalIntegerPadded
@[expose] public section

/-! The signed two-extra count uses the near-one padded/live ratio,
not their crude factors two and four. An explicit fixed exponent
makes the polynomial cost compatible with the already verified
shared integer cut. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival.Timeline

def markedTimeExponent (C J : ℕ) : ℝ :=
  (4*C:ℕ) + (11:ℝ)*27^3*C*(J:ℝ)^2

theorem stamped_near_padded_rate
    {n p d eta : ℝ} (hD : n*p^2 ≤ (11/10:ℝ)*d) (hd : 2 ≤ d)
    (hEta : 0 ≤ eta) (hEta1 : eta ≤ (1/10:ℝ)) (C J : ℕ) :
    let α := ((2*C*J:ℕ):ℝ)*((1+eta)^2*timeBudget d)
    let N := (27^3:ℝ)*n*J
    (1+2*d)^(4*C)*Real.exp (Real.exp 1*(N*p^2*α)) ≤
      (3:ℝ)^(4*C)*d^(markedTimeExponent C J) := by
  intro α N
  let K : ℝ := (27^3:ℝ)*C*(J:ℝ)^2
  have hd0 : 0 < d := by linarith
  have hLn := Real.log_nonneg (show 1 ≤ d by linarith)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hRel := (div_le_iff₀ hd0).mpr hD
  have hEta2 : (1+eta)^2 ≤ (121/100:ℝ) := by
    have h := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1+eta)
      (by linarith : 1+eta ≤ 11/10) 2
    norm_num at h ⊢
    exact h
  have hEq : N*p^2*α = K*((1+eta)^2*Real.log (1+2*d))*((n*p^2)/d) := by
    dsimp [N,α,timeBudget,K]
    push_cast
    field_simp [hd0.ne']
    ring
  have hPositive : 0 ≤ K*((1+eta)^2*Real.log (1+2*d)) := mul_nonneg hK
    (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith)))
  have hX : N*p^2*α ≤ 4*K*Real.log d := by
    rw [hEq]
    apply (mul_le_mul_of_nonneg_left hRel hPositive).trans
    have hh : (1+eta)^2*Real.log (1+2*d) ≤ (121/100:ℝ)*(3*Real.log d) :=
      mul_le_mul hEta2 (log_one_add_twice_le_three_log hd)
        (Real.log_nonneg (by linarith)) (by norm_num)
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hK)
      (show 0 ≤ (11/10:ℝ) by norm_num)
    exact he.trans (by nlinarith only [mul_nonneg hK hLn])
  have hExpOne : Real.exp 1 ≤ (11/4:ℝ) := by
    have hh := Real.exp_bound' (x:=(1:ℝ)) (n:=5) (by norm_num) le_rfl (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at hh
    linarith
  have hExp : Real.exp (Real.exp 1*(N*p^2*α)) ≤ d^(11*K) := by
    rw [Real.rpow_def_of_pos hd0]
    apply Real.exp_le_exp.mpr
    have hi := mul_le_mul_of_nonneg_left hX (Real.exp_nonneg 1)
    have hj := mul_le_mul_of_nonneg_right hExpOne (show 0 ≤ 4*K*Real.log d by positivity)
    nlinarith only [hi,hj]
  have hPow : (1+2*d)^(4*C) ≤ (3*d)^(4*C) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ (3*d)^(4*C)*d^(11*K) := mul_le_mul hPow hExp (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_assoc,← Real.rpow_natCast d (4*C),← Real.rpow_add hd0]
      congr 2
      unfold markedTimeExponent K
      ring

theorem two_extra_marked_exponent_small (a : ℕ) (ha : a ≤ 5) :
    sharedCutEta * (5+2*markedTimeExponent ((2*a+15)*2) 6) ≤ (1/8:ℝ) := by
  have haR : (a:ℝ) ≤ 5 := by exact_mod_cast ha
  unfold sharedCutEta markedTimeExponent
  push_cast
  norm_num
  linarith

end JSP960.TrueFourCycle

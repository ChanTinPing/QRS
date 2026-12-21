module

public import BookJointSurvivalUniformNominal
@[expose] public section

/-! Global raw tails beat the normalization even with logarithmically
many roots. The polynomial candidate count and polylogarithmic
renormalization are separated from the genuinely large raw depth. -/

namespace JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology Asymptotics

theorem log_square_budget {A E θ c : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hθ : 0 < θ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, A*Real.log x+E*(Real.log x)^2 ≤ c*x^θ := by
  let C := A+E+1
  have hC : 0 < C := by unfold C; linarith
  have hlog := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hθ).bound (div_pos hc hC)
  filter_upwards [hlog,eventually_ge_atTop (Real.exp 1)] with x hx hx₁
  have hx₀ : 0 < x := (Real.exp_pos _).trans_le hx₁
  have hl : 1 ≤ Real.log x := by
    rw [← Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx₁
  have hp : 0 ≤ x^θ := Real.rpow_nonneg hx₀.le _
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hp] at hx
  have hb : C*(Real.log x)^2 ≤ c*x^θ := by
    calc
      _ ≤ C*(c/C*(x^θ)) := mul_le_mul_of_nonneg_left hx hC.le
      _ = _ := by field_simp
  have hl' : Real.log x ≤ (Real.log x)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ Real.log x by linarith) (show 0 ≤ Real.log x-1 by linarith)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hl' hA) (le_refl _)).trans ?_
  apply le_trans _ hb
  unfold C
  nlinarith only [sq_nonneg (Real.log x)]

theorem raw_product_envelope_at {x N L A C ε θ : ℝ} {r s : ℕ}
    (hx : 1 ≤ x) (_hN : 0 ≤ N) (hL : 0 ≤ L) (_hA : 0 ≤ A) (_hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hNx : N ≤ x^A) (hLx : L ≤ x^ε)
    (hr : (r:ℝ) ≤ C*Real.log x) (hs : x^θ ≤ (s:ℝ)) :
    N*L^r*(1/2:ℝ)^s ≤
      Real.exp (A*Real.log x + (ε*C)*(Real.log x)^2 - Real.log 2*x^θ) := by
  have hx₀ : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLp : L^r ≤ x^(ε*(C*Real.log x)) := by
    calc
      _ ≤ (x^ε)^r := pow_le_pow_left₀ hL hLx _
      _ = x^(ε*r) := by rw [Real.rpow_mul hx₀.le,Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (mul_le_mul_of_nonneg_left hr hε)
  have hS : (1/2:ℝ)^s ≤ Real.exp (-Real.log 2 * x^θ) := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div],
      ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (s:ℝ)]
    exact mul_le_mul_of_nonpos_left hs (by linarith)
  calc
    _ ≤ x^A*x^(ε*(C*Real.log x))*Real.exp (-Real.log 2*x^θ) :=
      mul_le_mul (mul_le_mul hNx hLp (pow_nonneg hL _) (Real.rpow_nonneg hx₀.le _))
        hS (by positivity) (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos hx₀ A,Real.rpow_def_of_pos hx₀ (ε*(C*Real.log x)),
        ← Real.exp_add,← Real.exp_add]
      apply congrArg Real.exp
      ring

theorem raw_product_envelope_tends_zero {N L : ℕ → ℝ} {r s : ℕ → ℕ}
    {A C ε θ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hθ : 0 < θ)
    (hData : ∀ᶠ n : ℕ in atTop, 0 ≤ N n ∧ 0 ≤ L n ∧ N n ≤ (n:ℝ)^A ∧ L n ≤ (n:ℝ)^ε ∧
      (r n:ℝ) ≤ C*Real.log n ∧ (n:ℝ)^θ ≤ (s n:ℝ)) :
    Tendsto (fun n => N n*(L n)^(r n)*(1/2:ℝ)^(s n)) atTop (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : 0 < Real.log 2/2 := by positivity
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := hnat.eventually (log_square_budget hA (mul_nonneg hε hC) hθ h2')
  have hb := Real.tendsto_exp_atBot.comp
    (((tendsto_rpow_atTop hθ).comp hnat).const_mul_atTop_of_neg (show -(Real.log 2/2) < 0 by linarith))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [hData] with n hn
    exact mul_nonneg (mul_nonneg hn.1 (pow_nonneg hn.2.1 _)) (by positivity)
  · filter_upwards [hData,hlog,eventually_ge_atTop (1:ℕ)] with n hn hG hn1
    have h := raw_product_envelope_at (x:=(n:ℝ)) (by exact_mod_cast hn1) hn.1 hn.2.1 hA hC hε
      hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
    refine h.trans (Real.exp_le_exp.mpr ?_)
    change A*Real.log n+(ε*C)*(Real.log n)^2-Real.log 2*(n:ℝ)^θ ≤ -(Real.log 2/2)*(n:ℝ)^θ
    change A*Real.log n+(ε*C)*(Real.log n)^2 ≤ Real.log 2/2*(n:ℝ)^θ at hG
    linarith only [hG]

end JSP960.BookJointSurvival.Timeline


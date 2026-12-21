module

public import CriticalQueryTrueResidualSimplePathsAbortNumeric
@[expose] public section

/-! Absolute first-extra budget, after the mark endpoints have been
determined as the actual two tips. No polynomial cost for an arbitrary
position in a depth-dependent code is required. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
noncomputable section

theorem p3_three_path_factorial_sum_wide
    (S T U : Finset ℕ) {D H A : ℝ} (hD : 0<D) (hH : 0≤H) (hH' : H≤4*D) (hA : 0≤A)
    (f : ℕ→ℕ→ℕ→ℝ)
    (hf : ∀ a∈S,∀ b∈T,∀ c∈U,f a b c≤A*(scale D)^3*
      coeff (4*H*timeBudget D) a * coeff (4*H*timeBudget D) b * coeff (4*H*timeBudget D) c) :
    (∑ a∈S,∑ b∈T,∑ c∈U,f a b c)≤A*(scale D)^27 := by
  have hT := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD
  let x := 4*H*timeBudget D
  have hx : 0≤x := by positivity
  have hx' : x≤8*Real.log (scale D) := by
    calc
      _≤(16*D)*timeBudget D := mul_le_mul_of_nonneg_right (by linarith) hT
      _=_ := by unfold timeBudget scale; field_simp; ring
  have hExp : Real.exp (3*x)≤(scale D)^24 := by
    refine (Real.exp_le_exp.mpr (by linarith : 3*x≤24*Real.log (scale D))).trans_eq ?_
    rw [show (24:ℝ)=((24:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (scale_pos hD.le)]
  have hSum := three_chain_sum_le_exp S T U hx 0
  simp only [pow_zero,one_mul] at hSum
  have hFac : 0≤A*(scale D)^3 := mul_nonneg hA (pow_nonneg (scale_pos hD.le).le _)
  calc
    _≤∑ a∈S,∑ b∈T,∑ c∈U,A*(scale D)^3*coeff x a*coeff x b*coeff x c := by
      exact sum_le_sum fun a ha=>sum_le_sum fun b hb=>sum_le_sum fun c hc=>hf a ha b hb c hc
    _=A*(scale D)^3*(∑ a∈S,∑ b∈T,∑ c∈U,coeff x a*coeff x b*coeff x c) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      ring
    _≤A*(scale D)^3*Real.exp (3*x) := mul_le_mul_of_nonneg_left hSum hFac
    _≤A*(scale D)^3*(scale D)^24 := mul_le_mul_of_nonneg_left hExp hFac
    _=_ := by ring


theorem p3_quadratic_clock_word_factor (s : ℕ) :
    ((s:ℝ)+6)^2≤36*2^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have hStep : ((s:ℝ)+1+6)^2≤2*((s:ℝ)+6)^2 := by nlinarith [sq_nonneg (s:ℝ),(show 0≤(s:ℝ) by positivity)]
    calc
      _=((s:ℝ)+1+6)^2 := by push_cast; ring
      _≤_ := hStep
      _≤2*(36*2^s) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _=_ := by rw [pow_succ]; ring

theorem p3_factorial_budget_frozen_boundaries
    (A B C : Finset ℕ) (n s₀ : ℕ) {p D σ K : ℝ}
    (hn : 0<(n:ℝ)) (hp : 0<p) (hD : 1≤D) (hK : 0≤K)
    (F : ℕ→ℕ→ℕ→ℝ)
    (hF : ∀ a∈A,∀ b∈B,∀ c∈C,
      let s := a+b+c
      let S := (scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c
      F a b c ≤ K*(n:ℝ)^σ*((s:ℝ)+6)^2*
        (if s<s₀ then 2*D^s*p else (4*D)^(s-s₀))*S) :
    (∑ a∈A,∑ b∈B,∑ c∈C,F a b c)≤
      36*K*(n:ℝ)^σ*(2*p+(D^s₀)⁻¹)*(scale D)^27 := by
  have hD0 : 0<D := by positivity
  let x := 2*timeBudget D
  let Y := 36*K*(n:ℝ)^σ*(2*p+(D^s₀)⁻¹)
  let W := 8*D
  have hx : 0≤x := mul_nonneg (by norm_num) (JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD0)
  have hC (j : ℕ) : W^j*coeff x j=coeff (4*(4*D)*timeBudget D) j := by
    unfold coeff
    rw [←mul_div_assoc,←mul_pow]
    congr 1
    dsimp only [W,x]
    ring
  apply p3_three_path_factorial_sum_wide A B C hD0
    (show 0≤4*D by positivity) (le_refl _) (show 0≤Y by positivity) F
  intro a ha b hb c hc
  let s := a+b+c
  let T := (scale D)^3*coeff x a*coeff x b*coeff x c
  have hT : 0≤T := by
    unfold T
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (scale_pos hD0.le).le _) (coeff_nonneg hx a))
      (coeff_nonneg hx b)) (coeff_nonneg hx c)
  have hN : 0≤K*(n:ℝ)^σ := by positivity
  have hY : Y*(scale D)^3*coeff (4*(4*D)*timeBudget D) a * coeff (4*(4*D)*timeBudget D) b *
      coeff (4*(4*D)*timeBudget D) c=Y*W^s*T := by
    rw [←hC,←hC,←hC]
    dsimp only [s,T]
    simp only [pow_add]
    ring
  rw [hY]
  have hQ := p3_quadratic_clock_word_factor s
  have hI := hF a ha b hb c hc
  change F a b c≤K*(n:ℝ)^σ*((s:ℝ)+6)^2*(if s<s₀ then 2*D^s*p else (4*D)^(s-s₀))*T at hI
  refine hI.trans ?_
  have hM : (if s<s₀ then 2*D^s*p else (4*D)^(s-s₀))≥0 := by split <;> positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hQ hN) hM) hT).trans ?_
  apply mul_le_mul_of_nonneg_right _ hT
  have hCommon : 0≤36*(K*(n:ℝ)^σ) := by positivity
  have hLocal : 2^s*(if s<s₀ then 2*D^s*p else (4*D)^(s-s₀))≤W^s*(2*p+(D^s₀)⁻¹) := by
    by_cases hs : s<s₀
    · rw [if_pos hs]
      have hP : (2*D)^s≤W^s := pow_le_pow_left₀ (by positivity) (by unfold W; linarith) _
      calc
        _=(2*D)^s*(2*p) := by rw [mul_pow]; ring
        _≤W^s*(2*p) := mul_le_mul_of_nonneg_right hP (by positivity)
        _≤_ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · rw [if_neg hs]
      have hs' : s₀≤s := Nat.le_of_not_gt hs
      have hB : (4*D)^(s-s₀)≤(4*D)^s*(D^s₀)⁻¹ := by
        rw [←div_eq_mul_inv]
        apply (le_div_iff₀ (by positivity : 0<D^s₀)).mpr
        calc
          _≤(4*D)^(s-s₀)*(4*D)^s₀ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
          _=_ := by rw [←pow_add,Nat.sub_add_cancel hs']
      calc
        _≤2^s*((4*D)^s*(D^s₀)⁻¹) := mul_le_mul_of_nonneg_left hB (by positivity)
        _=W^s*(D^s₀)⁻¹ := by rw [show W=2*(4*D) by unfold W; ring,mul_pow (2:ℝ) (4*D) s]; ring
        _≤_ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  convert mul_le_mul_of_nonneg_left hLocal hCommon using 1 <;> dsimp only [Y] <;> ring

end
end JSP960.TerminalDegreeAdaptive


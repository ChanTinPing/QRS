module

public import BookPrivateCavityWheelTraceAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics
open scoped BigOperators

theorem spectralBudget_finite_sum (S l : ℝ) (k : ℕ)
    (hS : 0 ≤ S) (hl : 1 ≤ l) (hSl : S ≤ l) :
    (∑ j ∈ Finset.range k, (S*(1+2*S)*(2*(2:ℝ)+2))^j*(1+2*S)) ≤
      (k:ℝ)*3*18^k*l^(2*k+1) := by
  have hbase : S*(1+2*S)*(2*(2:ℝ)+2) ≤ 18*l^2 := by
    have h1 : 1+2*S ≤ 3*l := by linarith
    have h2 := mul_le_mul hSl h1 (show 0 ≤ 1+2*S by positivity) (by linarith : 0 ≤ l)
    linarith only [h2]
  calc
    _ ≤ ∑ _j ∈ Finset.range k, 3*18^k*l^(2*k+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_range.mp hj).le
      calc
        _ ≤ (18*l^2)^j*(3*l) := mul_le_mul
          (pow_le_pow_left₀ (by positivity) hbase _) (by linarith) (by positivity) (by positivity)
        _ = 3*18^j*l^(2*j+1) := by rw [mul_pow,← pow_mul,pow_succ]; ring
        _ ≤ _ := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj') (by norm_num)
          · exact pow_le_pow_right₀ hl (by omega)
          · positivity
          · positivity
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem eventually_semigroup_budget (k : ℕ) {γ v : ℝ}
    (hγ : 0 < γ) (hv : 0 < v) (hk : 4 ≤ γ*(k:ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∀ M S η : ℝ,
      0 ≤ M → M ≤ x → 0 ≤ S → S ≤ Real.log x → 0 ≤ η → η ≤ x^(-γ) →
      (∑ j ∈ Finset.range k, (S*(1+2*S)*(2*(2:ℝ)+2))^j*(1+2*S)) +
        M*(S*η)^k*Real.exp (S*η) ≤ x^v := by
  let K : ℝ := (k:ℝ)*3*18^k
  let p : ℕ := 2*k+1
  have h1 := IsLittleO.bound (IsLittleO.const_mul_left (isLittleO_log_rpow_rpow_atTop (p:ℝ) hv) K) (show (0:ℝ)<1/2 by norm_num)
  have h2 := IsLittleO.bound (isLittleO_log_rpow_atTop (show 0 < γ/2 by linarith)) (show (0:ℝ)<1 by norm_num)
  have h3 := (tendsto_rpow_atTop hv).eventually_ge_atTop (2*Real.exp 1)
  have h4 := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [h1,h2,h3,h4,eventually_ge_atTop (1:ℝ)] with x hx1 hx2 hx3 hx4 hx M S η hM hMx hS hSx hη hηx
  have hx0 : 0 < x := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),Real.rpow_natCast] at hx1
  rw [Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by positivity),one_mul] at hx2
  have hh := spectralBudget_finite_sum S (Real.log x) k hS hx4 hSx
  have hF : _ ≤ (1/2)*x^v := hh.trans hx1
  have hPx : S*η ≤ x^(-γ/2) := by
    have h := mul_le_mul (hSx.trans hx2) hηx hη (Real.rpow_nonneg hx0.le _)
    rwa [← Real.rpow_add hx0,show γ/2 + -γ = -γ/2 by ring] at h
  have hPx1 : S*η ≤ 1 := hPx.trans (by
    rw [← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have hPow : (S*η)^k ≤ x^(-2:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hPx k).trans ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by nlinarith only [hk])
  have hRx : M*(S*η)^k ≤ 1 := by
    calc
      _ ≤ x*x^(-2:ℝ) := mul_le_mul hMx hPow (by positivity) hx0.le
      _ = x^(-1:ℝ) := by
        calc
          _ = x^(1:ℝ)*x^(-2:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ _ := by
        rw [← Real.rpow_zero x]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hR : M*(S*η)^k*Real.exp (S*η) ≤ (1/2)*x^v := by
    refine (mul_le_mul hRx (Real.exp_le_exp.mpr hPx1) (Real.exp_nonneg _) (by norm_num)).trans ?_
    linarith only [hx3]
  exact (add_le_add hF hR).trans_eq (by ring)

theorem normalizedFinalTime_le_log {x D : ℝ} (hx : 3 ≤ x) (hD0 : 0 < D) (hD : D ≤ x) :
    normalizedFinalTime D ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  unfold normalizedFinalTime
  have hh : 1+2*D ≤ x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ x-3 by linarith) (show 0 ≤ x+1 by linarith)]
  have hlog := Real.log_le_log (show 0 < 1+2*D by positivity) hh
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith only [hlog]

theorem eventually_actual_cavity_stability_budget (k : ℕ) {a γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hγa : γ ≤ a) (hk : 8 ≤ γ*(k:ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∀ (R : Type*) [Fintype R], ∀ D δ β : ℝ,
      Real.sqrt (Fintype.card R) ≤ x → x^a ≤ D → D ≤ x →
      0 ≤ δ → δ ≤ x^(-a) → 0 ≤ β → β ≤ x^(-γ) →
      let t := normalizedFinalTime D
      let r := x^(-a/4)
      spectralBudget R t 2 (2*(δ+β)) k * t *
        (δ+2*(3*(8*t/D)+400*r^2))+8*t/D < r := by
  have hv : 0 < a/16 := by linarith
  have hγh : 0 < γ/2 := by linarith
  have hspec := eventually_semigroup_budget k hγh hv (by linarith only [hk])
  have hlog := IsLittleO.bound (isLittleO_log_rpow_atTop hv) (show (0:ℝ)<1 by norm_num)
  have hγevent := (tendsto_rpow_atTop hγh).eventually_ge_atTop 4
  have hAevent := (tendsto_rpow_atTop (show 0 < a/8 by linarith)).eventually_gt_atTop 857
  filter_upwards [hspec,hlog,hγevent,hAevent,eventually_ge_atTop (3:ℝ)] with
    x hspecx hlogx hγx hAx hx R inst D δ β hCard hDmin hDx hδ0 hδ hβ0 hβ
  let t := normalizedFinalTime D
  let r := x^(-a/4)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hD0 : 0 < D := (Real.rpow_pos_of_pos hx0 _).trans_le hDmin
  have ht0 : 0 ≤ t := (normalizedFinalTime_pos hD0).le
  have ht := normalizedFinalTime_le_log hx hD0 hDx
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul] at hlogx
  have ht' := ht.trans hlogx
  have hη : 2*(δ+β) ≤ x^(-γ/2) := by
    have hδ' := hδ.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -a ≤ -γ))
    have hh := mul_le_mul_of_nonneg_right hγx (Real.rpow_nonneg hx0.le (-γ))
    rw [← Real.rpow_add hx0,show γ/2 + -γ = -γ/2 by ring] at hh
    linarith only [hδ',hβ,hh]
  have hb : spectralBudget R t 2 (2*(δ+β)) k ≤ x^(a/16) := by
    exact hspecx _ _ _ (Real.sqrt_nonneg _) hCard ht0 ht (by positivity) (by simpa only [neg_div] using hη)
  have hinv : D⁻¹ ≤ x^(-a) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hDmin
  have hh : t/D ≤ x^(-a/2) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul ht' hinv (inv_nonneg.mpr hD0.le) (Real.rpow_nonneg hx0.le _)).trans ?_
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hδ' := hδ.trans (Real.rpow_le_rpow_of_exponent_le hx1 (show -a ≤ -a/2 by linarith))
  have hr : r^2 = x^(-a/2) := by
    unfold r
    rw [← Real.rpow_two,← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hForce : δ+2*(3*(8*t/D)+400*r^2) ≤ 849*x^(-a/2) := by
    calc
      _ = δ+48*(t/D)+800*r^2 := by ring
      _ ≤ _ := by linarith only [hh,hδ',hr]
  have hNon : 0 ≤ δ+2*(3*(8*t/D)+400*r^2) := by positivity
  have hp : spectralBudget R t 2 (2*(δ+β)) k*t ≤ x^(a/16)*x^(a/16) :=
    mul_le_mul hb ht' ht0 (Real.rpow_nonneg hx0.le _)
  calc
    _ ≤ (x^(a/16)*x^(a/16))*(849*x^(-a/2)) + 8*x^(-3*a/8) := by
      apply add_le_add (mul_le_mul hp hForce hNon (by positivity))
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hh.trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) (by norm_num)
    _ = 857*x^(-3*a/8) := by
      rw [← Real.rpow_add hx0]
      rw [show x^(a/16+a/16)*(849*x^(-a/2)) = 849*(x^(a/16+a/16)*x^(-a/2)) by ring,
        ← Real.rpow_add hx0, show a/16+a/16 + -a/2 = -3*a/8 by ring]
      ring
    _ < _ := by
      have h := mul_lt_mul_of_pos_right hAx (Real.rpow_pos_of_pos hx0 (-3*a/8))
      rw [← Real.rpow_add hx0,show a/8 + -3*a/8 = -a/4 by ring] at h
      exact h

end JSP960.BookPrivateCavity


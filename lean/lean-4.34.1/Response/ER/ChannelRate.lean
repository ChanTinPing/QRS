module

public import Response.ER.Reveal
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Channel
variable {k : ℕ} {d : ℝ}

theorem contract (hk : 2 ≤ k) (hl : 128 ≤ log k)
    (h1 : 1.9*k*log k ≤ d) (h2 : d ≤ 3*k*log k) : k * coeff k d < 1 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hm : (0:ℝ) < k-1 := by linarith
  have hL : 0 < log k := by linarith
  have hd : 0 ≤ d := le_trans (by positivity) h1
  have hx : 12 * log k < exp (0.8 * log k) := by
    apply lt_of_lt_of_le _ (quadratic_le_exp_of_nonneg (by positivity))
    nlinarith
  let f := 1-1.97/(k:ℝ)
  let c := invbase k
  have hc : c ≤ 2 := by
    change (1-1/(k:ℝ))⁻¹ ≤ 2
    rw [inv_le_iff_one_le_mul₀ (base_pos hk)]
    have : 1/(k:ℝ) ≤ 1/2 := by gcongr
    linarith
  have hv : (1-f)*k = 1.97 := by unfold f; field_simp; ring
  have hw : (1-c*f)*(k-1:ℝ) = 0.97 := by
    have he : c*((k:ℝ)-1) = k := by
      unfold c invbase
      rw [show 1-1/(k:ℝ) = (k-1)/k by field_simp]
      field_simp
    linarith [congrArg (fun t => t*f) he]
  have hA : 2.8*log k ≤ d*(1-f) := by
    have ht : 0 < 1-f := pos_of_mul_pos_left (by rw [hv]; norm_num : 0 < (1-f)*k) hp.le
    linarith [mul_le_mul_of_nonneg_right h1 ht.le,congrArg (fun t => t*log k) hv]
  have hB : 1.8*log k ≤ d*(1-c*f) := by
    have ht : 0 < 1-c*f := pos_of_mul_pos_left
      (by rw [hw]; norm_num : 0 < (1-c*f)*(k-1:ℝ)) hm.le
    linarith [mul_le_mul_of_nonneg_right h1 ht.le,congrArg (fun t => t*log k) hw,
      mul_pos ht hL]
  have ha : k*d*exp (d*(f-1)) < 1/2 := by
    rw [show d*(f-1) = -(d*(1-f)) by ring,exp_neg,← div_eq_mul_inv,
      div_lt_iff₀ (exp_pos _)]
    have he := exp_le_exp.mpr hA
    rw [show 2.8*log k = log k + log k + 0.8*log k by ring,
      exp_add,exp_add,exp_log hp] at he
    linarith [mul_le_mul_of_nonneg_left h2 hp.le,show 0 < (k:ℝ)*k*log k by positivity,mul_lt_mul_of_pos_left hx (mul_pos hp hp)]
  have hb : d*c*exp (d*(c*f-1)) < 1/2 := by
    rw [show d*(c*f-1) = -(d*(1-c*f)) by ring,exp_neg,← div_eq_mul_inv,
      div_lt_iff₀ (exp_pos _)]
    have he := exp_le_exp.mpr hB
    rw [show 1.8*log k = log k + 0.8*log k by ring,exp_add,exp_log hp] at he
    linarith [mul_le_mul_of_nonneg_left hc hd,mul_lt_mul_of_pos_left hx hp]
  unfold coeff factor
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  dsimp [f,c] at ha hb
  linarith
theorem fixed {I : Type} [Fintype I] {μ : Probe.Law I} {P : I → Letter k} {U : I → ℝ}
    (h : Near μ P) (hu : ∀ i, 0 ≤ U i ∧ U i ≤ 1) (hl : 128 ≤ log k)
    (h1 : 1.9*k*log k ≤ d) (h2 : d ≤ 3*k*log k)
    (hy : ∀ a, HasSum (fun n => poissonMass d n * run μ n (score P U a)) (input μ P a)) :
    ∀ i, 0 < μ.w i → ∀ a, (P i).p a = 0 ∨ (P i).p a = 1 :=
  h.reveal hu (le_trans (mul_nonneg (by positivity) (by linarith)) h1) (contract h.size hl h1 h2) hy
end Response.ER.Channel

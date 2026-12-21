module

public import QuantitativeTiltCenter
@[expose] public section

/-! # The pointwise soft maximum, with its exact logarithmic remainder -/

namespace QuantitativeTilt
open BorelTilt MeasureTheory Real
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

theorem pair_affine (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (x : I → ℝ) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    pair μ A 1 x (fun t => a * f t + b) = a * pair μ A 1 x f + b := by
  have h := integrable_replicas hA hb 1 x hf
  have h₁ := integrable_replicas hA hb 1 x (f := fun _ => 1) (by fun_prop)
  simp only [mul_one] at h₁
  let d := density μ A 1 x
  have hd : (∫ z, d z.1 * d z.2 ∂μ.prod μ) = 1 := by
    rw [integral_prod_mul d d, density_total hA hb, one_mul]
  calc
    _ = ∫ z, a * (d z.1 * d z.2 * f (overlap (A z.1) (A z.2))) +
          b * (d z.1 * d z.2) ∂μ.prod μ :=
      integral_congr_ae (ae_of_all _ fun z => by unfold d; ring)
    _ = _ := by
      rw [integral_add (h.const_mul a) (h₁.const_mul b), integral_const_mul,
        integral_const_mul, hd, mul_one]
      rfl

theorem pair_le (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (x : I → ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≤ g t) : pair μ A 1 x f ≤ pair μ A 1 x g := by
  have hd (u) : 0 ≤ density μ A 1 x u :=
    div_nonneg (exp_pos _).le (partition_pos hA hb 1 x).le
  exact integral_mono (integrable_replicas hA hb 1 x hf)
    (integrable_replicas hA hb 1 x hg) fun z =>
      mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hd z.1) (hd z.2))

theorem pair_jensen (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (x : I → ℝ) {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hr : 0 < R) :
    pair μ A 1 x f ≤ log (pair μ A 1 x (fun t => exp (R * f t))) / R := by
  rw [le_div_iff₀ hr, mul_comm, le_log_iff_exp_le
    (pair_pos hA hb _ _ (by fun_prop) (fun _ => exp_pos _))]
  let m := R * pair μ A 1 x f
  have h (t : ℝ) : (exp m * R) * f t + exp m * (1-m) ≤ exp (R*f t) := by
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (R*f t - m)) (exp_pos m).le
    rw [← exp_add, add_sub_cancel] at ha
    linarith
  have hh := pair_le hA hb x (by fun_prop) (by fun_prop) h
  rw [pair_affine hA hb _ hf] at hh
  refine le_trans (le_of_eq ?_) hh
  change exp m = exp m * R * pair μ A 1 x f + exp m * (1-m)
  rw [mul_assoc]
  change exp m = exp m * m + exp m * (1-m)
  ring

theorem soft_max (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (x : I → ℝ) {R : ℝ} (hr : 0 < R) :
    let U := pair μ A 1 x (fun t => exp (R * max (-t) 0))
    let a := moment μ A R x
    pair μ A 1 x (fun t => max (-t) 0) ≤ log U / R ∧
      log U / R ≤ log (1 + exp (R*a)) / R ∧
      log (1 + exp (R*a)) / R ≤ max a 0 + log 2 / R := by
  intro U a
  refine ⟨pair_jensen hA hb x (by fun_prop) hr, ?_, ?_⟩
  · have he : exp (R*a) = pair μ A 1 x (fun t => exp (-R * t)) := by
      unfold a moment
      rw [mul_div_cancel₀ _ hr.ne', exp_log (pair_pos hA hb _ _ (by fun_prop) (fun _ => exp_pos _))]
    have h (t : ℝ) : exp (R * max (-t) 0) ≤ 1 * exp (-R*t) + 1 := by
      rcases le_total (-t) 0 with hp|hp
      · rw [max_eq_right hp,mul_zero,exp_zero]
        linarith [exp_pos (-R*t)]
      · rw [max_eq_left hp, mul_neg, neg_mul, one_mul]
        exact le_add_of_nonneg_right zero_le_one
    have hh := pair_le hA hb x (by fun_prop) (by fun_prop) h
    rw [pair_affine hA hb x (f := fun t => exp (-R*t)) (by fun_prop), one_mul, add_comm] at hh
    rw [he]
    exact div_le_div_of_nonneg_right (log_le_log
      (pair_pos hA hb _ _ (by fun_prop) (fun _ => exp_pos _)) hh) hr.le
  · have h₁ : 1 ≤ exp (R*max a 0) := one_le_exp (mul_nonneg hr.le (le_max_right _ _))
    have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left a 0) hr.le)
    have hh := log_le_log (by positivity : 0 < 1 + exp (R*a))
      (show 1 + exp (R*a) ≤ exp (R*max a 0) * 2 by linarith)
    rw [log_mul (exp_pos _).ne' (by norm_num), log_exp] at hh
    rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', mul_comm (max _ _)]
    exact hh

end
end QuantitativeTilt

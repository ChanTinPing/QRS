module

public import FVCompareShrink
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

/-!
# Moment matching with a Gaussian component

Couple the replacement variable to the original variable. The increment
is dominated by a constant plus a Gaussian absolute value, independent of
the original variable. Thus the mixed cubic error has finite expectation
even when the original third absolute moment is infinite.
-/

namespace FVCompare
open MeasureTheory ProbabilityTheory Real
noncomputable section

def joint (ν : Measure ℝ) := ν.prod (gaussianReal 0 1)

instance joint_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (joint ν) := by unfold joint; infer_instance

def repl (r : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) := r z.1 + τ * z.2

def cost (r : ℝ → ℝ) (τ : ℝ) (z : ℝ × ℝ) :=
  (z.1^2 + (repl r τ z)^2) * |repl r τ z - z.1|

private theorem gauss_first : Integrable id (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by simp)).integrable (by norm_num)

private theorem gauss_second : Integrable (fun x => x^2) (gaussianReal 0 1) := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (↑(2 : ℕ)) (by simp)
  simpa only [id_eq, Real.norm_eq_abs, sq_abs] using h.integrable_norm_pow'

private theorem gauss_variance : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

variable {ν : Measure ℝ} {r : ℝ → ℝ} {τ K : ℝ}

theorem meas_repl (hm : Measurable r) (τ : ℝ) : Measurable (repl r τ) := by
  unfold repl
  fun_prop

variable [IsProbabilityMeasure ν]

theorem first_repl (hr : Shrink ν r τ K) :
    Integrable (repl r τ) (joint ν) ∧ (∫ z, repl r τ z ∂joint ν) = 0 := by
  have h₁ : Integrable (fun z => r z.1) (joint ν) := hr.first.comp_fst (gaussianReal 0 1)
  have h₂ : Integrable (fun z => τ * z.2) (joint ν) :=
    (gauss_first.comp_snd ν).const_mul τ
  refine ⟨h₁.add h₂, ?_⟩
  unfold repl
  rw [integral_add h₁ h₂, integral_const_mul, joint, integral_fun_fst r,
    integral_fun_snd (fun x => x), hr.zero, integral_id_gaussianReal]
  simp

theorem second_repl (hr : Shrink ν r τ K) :
    Integrable (fun z => (repl r τ z)^2) (joint ν) ∧
    (∫ z, (repl r τ z)^2 ∂joint ν) = ∫ x, x^2 ∂ν := by
  have he : (fun z => (repl r τ z)^2) = fun z : ℝ × ℝ =>
      (r z.1)^2 + τ^2 * z.2^2 + (2*τ) * (r z.1 * z.2) := by
    funext z; unfold repl; ring
  have h₁ : Integrable (fun z => (r z.1)^2) (joint ν) := hr.second.comp_fst (gaussianReal 0 1)
  have h₂ := (gauss_second.comp_snd ν).const_mul (τ^2)
  have h₃ : Integrable (fun z => (2*τ) * (r z.1 * z.2)) (joint ν) :=
    (hr.first.mul_prod gauss_first).const_mul (2*τ)
  have ha : Integrable (fun z => (r z.1)^2 + τ^2*z.2^2) (joint ν) := h₁.add h₂
  rw [he]
  refine ⟨ha.add h₃, ?_⟩
  rw [integral_add ha h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    joint, integral_fun_fst (fun x => (r x)^2), integral_fun_snd (fun x => x^2),
    integral_prod_mul r (fun x => x), gauss_variance, integral_id_gaussianReal]
  simpa using hr.balance

theorem integrable_cost (hr : Shrink ν r τ K) (hv : 0 < ∫ x, x^2 ∂ν) :
    Integrable (cost r τ) (joint ν) := by
  let d (x : ℝ) := K + |τ * x|
  have hd : ∀ x, 0 ≤ d x := fun x => add_nonneg hr.bound.le (abs_nonneg _)
  have h₃ : MemLp d (↑(3 : ℕ)) (gaussianReal 0 1) := by
    have hg := memLp_id_gaussianReal' (μ := 0) (v := 1) (↑(3 : ℕ)) (by simp)
    simpa only [id_eq, Real.norm_eq_abs, Pi.add_def, d] using
      ((memLp_const K).add (hg.const_mul τ).norm)
  have h₁ := h₃.integrable (by norm_num)
  have h₄ : Integrable (fun x => d x ^ 3) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hd _)] using h₃.integrable_norm_pow'
  have hu : Integrable (fun z : ℝ × ℝ => 3 * (z.1^2 * d z.2) + 2 * d z.2^3) (joint ν) :=
    (((finite_second hv).mul_prod h₁).const_mul 3).add ((h₄.comp_snd ν).const_mul 2)
  have hm := meas_repl hr.meas τ
  have hc : Measurable (cost r τ) := by unfold cost; fun_prop
  refine hu.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have ha : |repl r τ z - z.1| ≤ d z.2 := by
    rw [repl, add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add (hr.close _) le_rfl)
  have hb : (repl r τ z)^2 ≤ 2*z.1^2 + 2*d z.2^2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (2*z.1 - repl r τ z)]
  rw [cost, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _))]
  refine (mul_le_mul (add_le_add le_rfl hb) ha (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end
end FVCompare

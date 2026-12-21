module

public import FVCompareShrink
public import Scales
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-! # Releasing the variance in an arbitrary bounded set

The residual equals the original variable off the set and its conditional
mean on the set. This supplies Gaussian variance p τ², where p is the set
mass and τ its conditional standard deviation. A scalar comparison for D
keeps τ in the argument at cost of a factor 1/p in the final bound.
-/

namespace FVConditional
open MeasureTheory Real FVCompare Scales
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def center (ν : Measure ℝ) (s : Set ℝ) : ℝ := (∫ x in s, x ∂ν) / ν.real s

def variance (ν : Measure ℝ) (s : Set ℝ) : ℝ :=
  (∫ x in s, (x - center ν s)^2 ∂ν) / ν.real s

/-- The residual has bounded displacement and releases exactly the
conditional variance multiplied by the set mass. -/
theorem release (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) {s : Set ℝ} (hs : MeasurableSet s)
    {B : ℝ} (hb : ∀ x ∈ s, |x| ≤ B) (hp : 0 < ν.real s) (ht : 0 < variance ν s) :
    ∃ R K, Shrink ν R (√(ν.real s) * √(variance ν s)) K := by
  change Integrable (fun x : ℝ => x) ν at hi
  let b := center ν s
  let f := s.indicator (fun x : ℝ => x-b)
  let R := fun x => x - f x
  let K := 1 + |B| + |b|
  have hK : 0 < K := by unfold K; positivity
  have hf : Measurable f := (measurable_id.sub_const b).indicator hs
  have hf₁ : Integrable f ν := (hi.sub (integrable_const b)).indicator hs
  have hf₀ : (∫ x, f x ∂ν) = 0 := by
    unfold f
    rw [integral_indicator hs, integral_sub hi.restrict (integrable_const _),
      setIntegral_const, smul_eq_mul]
    unfold b center
    rw [mul_div_cancel₀ _ hp.ne', sub_self]
  have hc (x : ℝ) : |f x| ≤ K := by
    by_cases hx : x ∈ s
    · rw [show f x = x - b from Set.indicator_of_mem hx _]
      exact (abs_sub x b).trans (by unfold K; linarith [hb x hx, le_abs_self B])
    · rw [show f x = 0 from Set.indicator_of_notMem hx _, abs_zero]
      exact hK.le
  have hf₂ : Integrable (fun x => f x ^ 2) ν := by
    refine (integrable_const (K^2)).mono' (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc x) _
  have hff : (∫ x, f x ^ 2 ∂ν) = ν.real s * variance ν s := by
    have he : (fun x => f x ^ 2) = s.indicator (fun x => (x-b)^2) := by
      funext x
      by_cases h : x ∈ s <;> simp [f,h]
    rw [he, integral_indicator hs, variance, mul_div_cancel₀ _ hp.ne']
  have he : (fun x => R x ^ 2) = fun x => x^2 - f x ^ 2 - (2*b) * f x := by
    funext x
    by_cases h : x ∈ s <;> simp [R,f,h]
    ring
  have hx := finite_second hv
  refine ⟨R,K, mul_pos (sqrt_pos_of_pos hp) (sqrt_pos_of_pos ht), hK,
    measurable_id.sub hf, ?_, hi.sub hf₁, ?_, ?_, ?_⟩
  · intro x
    simpa only [R, sub_right_comm, sub_self, zero_sub, abs_neg] using hc x
  · unfold R
    rw [integral_sub hi hf₁, hf₀, sub_zero]
    exact hm
  · rw [he]
    exact (hx.sub hf₂).sub (hf₁.const_mul _)
  · rw [he, integral_sub (show Integrable (fun x => x^2-f x^2) ν from hx.sub hf₂) (hf₁.const_mul (2*b)), integral_sub hx hf₂,
      integral_const_mul, hf₀, hff, mul_pow, sq_sqrt hp.le, sq_sqrt ht.le]
    ring

/-- Reducing the strength by √p costs at most the factor 1/p.
The estimate also covers strengths straddling the cutoff at log v = 32. -/
theorem dilation {p x : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hx : 0 < x) :
    p * D (√p * x) ≤ D x := by
  let y := √p * x
  have hy : 0 < y := by unfold y; positivity
  have h₁ : D y ≤ 1 := by
    unfold D
    split
    · exact le_rfl
    · exact min_le_left _ _
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hp.le).trans (by simpa using hu : p * 1 ≤ 1)
  by_cases h : log x < 32
  · rw [show D x = 1 by rw [D, ite_eq_left h]]
    exact h₂
  have h₃ : 32 ≤ log x := not_lt.mp h
  have hx' : 0 < log x := by linarith
  have hn : 32 ≤ 8 * log (log x) + 17 := by
    have h₄ : exp 2 ≤ log x := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
      nlinarith only [h₃, exp_one_lt_d9, exp_pos 1]
    linarith only [(le_log_iff_exp_le hx').mpr h₄]
  have hl : log y = log p / 2 + log x := by
    rw [show y = √p * x by rfl, log_mul (sqrt_pos_of_pos hp).ne' hx.ne', log_sqrt hp.le]
  have he : p * log x ≤ p * log y + (1-p)/2 := by
    have hz := mul_le_mul_of_nonneg_left (add_one_le_exp (-log p)) hp.le
    rw [exp_neg, exp_log hp, mul_inv_cancel₀ hp.ne'] at hz
    rw [hl]
    linarith
  rw [show D x = min 1 ((8 * log (log x) + 17) / log x) from ite_eq_right h]
  refine le_min h₂ ((le_div_iff₀ hx').mpr ?_)
  change p * D y * log x ≤ _
  rw [D]
  split
  · rename_i ht
    rw [mul_one]
    linarith only [he, hn, mul_le_mul_of_nonneg_left ht.le hp.le, hu]
  · rename_i ht
    have h₄ : 32 ≤ log y := not_lt.mp ht
    have hy' : 0 < log y := by linarith
    have h₅ : p * log x ≤ log y := by
      nlinarith only [he, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₄), hu]
    have h₆ := log_le_log hy' (log_le_log hy (mul_le_of_le_one_left hx.le (sqrt_le_one.mpr hu)))
    have hn' : 0 ≤ 8 * log (log y) + 17 := by
      linarith only [log_nonneg (show 1 ≤ log y by linarith)]
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hp.le hx'.le)).trans ?_
    refine (mul_le_mul_of_nonneg_right h₅ (div_nonneg hn' hy'.le)).trans ?_
    rw [mul_div_cancel₀ _ hy'.ne']
    linarith

end
end FVConditional

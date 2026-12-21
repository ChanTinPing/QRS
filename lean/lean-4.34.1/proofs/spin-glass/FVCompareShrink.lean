module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
@[expose] public section

/-!
# Freeing a strictly positive variance with a bounded change

Subtract x/(1+|x|), then center. The second moment decreases strictly
on every nonzero law. The removed variance can be supplied by an
independent Gaussian without removing the tail of the original variable.
-/

namespace FVCompare
open MeasureTheory Real
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem finite_second (hv : 0 < ∫ x, x^2 ∂ν) : Integrable (fun x => x^2) ν := by
  by_contra h
  rw [integral_undef h] at hv
  exact (lt_irrefl _) hv

def clip (x : ℝ) := x / (1+|x|)

private theorem clip_bound (x : ℝ) : |clip x| ≤ 1 := by
  have hp : 0 < 1+|x| := by positivity
  rw [clip, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  linarith

private theorem gain {x : ℝ} (h : x ≠ 0) : (x - clip x)^2 < x^2 := by
  have hd : 0 < 1+|x| := by positivity
  have he : x - clip x = x * (|x|/(1+|x|)) := by
    unfold clip
    field_simp
    ring
  have ha : |x| / (1+|x|) < 1 := by rw [div_lt_iff₀ hd]; linarith
  have hb : (|x| / (1+|x|))^2 < 1 := by
    nlinarith [show 0 ≤ |x| / (1+|x|) by positivity]
  rw [he, mul_pow]
  exact mul_lt_of_lt_one_right (sq_pos_of_ne_zero h) hb

structure Shrink (ν : Measure ℝ) (r : ℝ → ℝ) (τ K : ℝ) : Prop where
  pos : 0 < τ
  bound : 0 < K
  meas : Measurable r
  close : ∀ x, |r x - x| ≤ K
  first : Integrable r ν
  zero : (∫ x, r x ∂ν) = 0
  second : Integrable (fun x => (r x)^2) ν
  balance : (∫ x, r x ^ 2 ∂ν) + τ^2 = ∫ x, x^2 ∂ν

theorem shrink (hi : Integrable id ν) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∃ (r : ℝ → ℝ) (τ K : ℝ), Shrink ν r τ K := by
  let y (x : ℝ) := x - clip x
  have hm : Measurable clip := by unfold clip; fun_prop
  have hym : Measurable y := measurable_id.sub hm
  have hc : Integrable clip ν := (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact clip_bound x)
  have hy : Integrable y ν := hi.sub hc
  have hx₂ := finite_second hv
  have hle (x : ℝ) : y x ^ 2 ≤ x^2 := by
    rcases eq_or_ne x 0 with h | h
    · simp [h, y, clip]
    · exact (gain h).le
  have hy₂ : Integrable (fun x => y x ^ 2) ν :=
    hx₂.mono' (hym.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle x)
  have hdrop : (∫ x, y x ^ 2 ∂ν) < ∫ x, x^2 ∂ν := by
    have hg : Integrable (fun x => x^2 - y x ^ 2) ν := hx₂.sub hy₂
    have hs : 0 < ν (Function.support (fun x : ℝ => x^2)) :=
      (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg x) hx₂).mp hv
    have hs' : 0 < ν (Function.support (fun x : ℝ => x^2 - y x ^ 2)) := by
      refine hs.trans_le (measure_mono fun x hx => ?_)
      have hn : x ≠ 0 := by intro h; simp [Function.mem_support, h] at hx
      exact (sub_pos.mpr (gain hn)).ne'
    have ht := (integral_pos_iff_support_of_nonneg
      (fun x => sub_nonneg.mpr (hle x)) hg).mpr hs'
    rw [integral_sub hx₂ hy₂] at ht
    exact sub_pos.mp ht
  let m := ∫ x, y x ∂ν
  let r (x : ℝ) := y x - m
  let τ := √((∫ x, x^2 ∂ν) - ∫ x, r x^2 ∂ν)
  have hr : (fun x => r x ^ 2) = fun x => y x ^ 2 - (2*m) * y x + m^2 := by
    funext x; unfold r; ring
  have he : (∫ x, r x ^ 2 ∂ν) = (∫ x, y x ^ 2 ∂ν) - m^2 := by
    have hh : Integrable (fun x => y x ^ 2 - (2*m) * y x) ν := hy₂.sub (hy.const_mul (2*m))
    rw [hr, integral_add hh (integrable_const _),
      integral_sub hy₂ (hy.const_mul (2*m)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    unfold m
    ring
  have hpos : 0 < (∫ x, x^2 ∂ν) - ∫ x, r x^2 ∂ν := by linarith [sq_nonneg m]
  refine ⟨r, τ, 1 + |m|, sqrt_pos_of_pos hpos, by positivity, hym.sub measurable_const,
    ?_, hy.sub (integrable_const _), ?_, ?_, ?_⟩
  · intro x
    rw [show r x - x = -clip x - m by unfold r y; ring]
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact clip_bound x) le_rfl)
  · unfold r
    rw [integral_sub hy (integrable_const _), integral_const]
    simp [m]
  · rw [hr]
    exact (hy₂.sub (hy.const_mul (2*m))).add (integrable_const _)
  · rw [show τ^2 = _ from sq_sqrt hpos.le]
    ring

end
end FVCompare

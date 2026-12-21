module

public import FVRankIdentity
public import FVRankOdds
@[expose] public section

/-! # The original rank estimate on a terminal edge

The law may have atoms, and no moments are required. With the two
one-sided mass hypotheses, the same constants hold under the odds
identity as for a finite bias. In particular a frozen spin is allowed.
-/

namespace FVRank
open FVTerminal MeasureTheory Real
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {m : ℝ → ℝ} {θ a p : ℝ}

theorem absolute_integrable (hf : Measurable m) (hm : ∀ x, |m x| ≤ 1) :
    Integrable (fun z => |m z.1 - m z.2|) (ν.prod ν) := by
  have he : Measurable (fun z : ℝ × ℝ => |m z.1 - m z.2|) := by
    simp only [← Real.norm_eq_abs]
    fun_prop
  refine int_bound he 2 fun z => ?_
  rw [abs_abs]
  exact (abs_sub _ _).trans (by linarith [hm z.1, hm z.2])

theorem side_average (ha : 0 ≤ a) (ht : 0 ≤ θ)
    (hp : p ≤ ν.real (Set.Ici a)) (hn : p ≤ ν.real (Set.Iic (-a)))
    (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (x : ℝ) :
    p * (1-exp (-(2*(a*θ)))) * gap m x / 2 ≤ ∫ y, |m x - m y| ∂ν := by
  have hf := (monotone hm ho ht).measurable
  have hi : Integrable (fun y => |m x - m y|) ν := by
    have he : Measurable (fun y => |m x - m y|) := by
      simp only [← Real.norm_eq_abs]
      fun_prop
    refine int_bound he 2 fun y => ?_
    rw [abs_abs]
    exact (abs_sub _ _).trans (by linarith [hm x,hm y])
  let b := (1-exp (-(2*(a*θ)))) * gap m x / 2
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))) (gap_range hm x).1) (by norm_num)
  have hset (S : Set ℝ) (hs : MeasurableSet S) (hν : p ≤ ν.real S)
      (hfar : ∀ y ∈ S, a ≤ |y-x|) :
      p * b ≤ ∫ y, |m x - m y| ∂ν := by
    have hle : ∀ y, S.indicator (fun _ => b) y ≤ |m x - m y| := by
      intro y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy,abs_sub_comm]
        exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
          (by linarith [jump_exp hm ho ht ha (hfar y hy)])
      · rw [Set.indicator_of_notMem hy]
        exact abs_nonneg _
    have h := integral_mono ((integrable_const b).indicator hs) hi hle
    rw [integral_indicator_const _ hs, smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_right hν hb).trans h
  rw [mul_assoc, mul_div_assoc]
  change p * b ≤ _
  rcases le_total x 0 with hx|hx
  · refine hset _ measurableSet_Ici hp fun y hy => ?_
    exact (show a ≤ y-x by linarith [Set.mem_Ici.mp hy]).trans (le_abs_self _)
  · refine hset _ measurableSet_Iic hn fun y hy => ?_
    exact (show a ≤ -(y-x) by linarith [Set.mem_Iic.mp hy]).trans (neg_le_abs _)

/-- The exponential version of the one-edge inequality. -/
theorem exponential (ha : 0 ≤ a) (ht : 0 ≤ θ)
    (hp : p ≤ ν.real (Set.Ici a)) (hn : p ≤ ν.real (Set.Iic (-a)))
    (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) :
    p * (1-exp (-(2*(a*θ)))) / 8 * (∫ x, gap m x ∂ν) ≤ ∫ x, z ν x * m x ∂ν := by
  have hmo := monotone hm ho ht
  have hf := hmo.measurable
  have hi := absolute_integrable (ν := ν) hf hm
  have hg : Integrable (gap m) ν := by
    refine int_bound (by unfold gap; fun_prop) 1 fun x => ?_
    rw [abs_of_nonneg (gap_range hm x).1]
    exact (gap_range hm x).2
  have h := integral_mono ((hg.const_mul (p * (1-exp (-(2*(a*θ)))))).div_const 2)
    hi.integral_prod_left (side_average ha ht hp hn hm ho)
  rw [covariance ν hf hm hmo,integral_prod _ hi]
  rw [integral_div,integral_const_mul] at h
  linarith

/-- The original coefficient, with closed endpoints for both mass bounds. -/
theorem lower (ha : 0 ≤ a) (ht : 0 ≤ θ) (hp₀ : 0 ≤ p)
    (hp : p ≤ ν.real (Set.Ici a)) (hn : p ≤ ν.real (Set.Iic (-a)))
    (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) :
    (p * tanh a / 8) * min 1 θ * (∫ x, 1 - m x ^ 2 ∂ν) ≤ ∫ x, z ν x * m x ∂ν := by
  refine le_trans ?_ (exponential ha ht hp hn hm ho)
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun x => (gap_range hm x).1))
  linarith [mul_le_mul_of_nonneg_left (scale_jump ha ht) hp₀]

theorem finite_bias (ha : 0 ≤ a) (ht : 0 ≤ θ) (hp₀ : 0 ≤ p)
    (hp : p ≤ ν.real (Set.Ici a)) (hn : p ≤ ν.real (Set.Iic (-a))) (b : ℝ) :
    (p * tanh a / 8) * min 1 θ * (∫ x, 1 - tanh (b+θ*x)^2 ∂ν) ≤
      ∫ x, z ν x * tanh (b+θ*x) ∂ν :=
  lower ha ht hp₀ hp hn (fun _ => (abs_tanh_lt_one _).le) (tanh_odds b θ)

end
end FVRank

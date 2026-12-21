module

public import FVTerminalScalar
public import Mathlib.Basic.Real.Sign
@[expose] public section

/-! # Covariance for the centered distributional rank

Unlike the single threshold statistic in FVTerminalScalar, this score
uses every possible cutoff by comparing with an independent sample.
Ties contribute zero, including at atoms of the input law.
-/

namespace FVRank
open MeasureTheory Real FVTerminal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℝ → ℝ}

def z (ν : Measure ℝ) (x : ℝ) := (1/2:ℝ) * ∫ y, Real.sign (x-y) ∂ν

theorem measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem sign_bound (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h|h|h <;> norm_num [h]

theorem z_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measurable (z ν) := by
  have h : Measurable (fun p : ℝ × ℝ => Real.sign (p.1-p.2)) :=
    measurable_sign.comp (measurable_fst.sub measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.const_mul _

theorem z_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    |z ν x| ≤ 1/2 := by
  have h : ‖∫ y, Real.sign (x-y) ∂ν‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq ?_
    · exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact sign_bound _
    · simp
  rw [Real.norm_eq_abs] at h
  rw [z,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact mul_le_of_le_one_right (by norm_num) h

theorem z_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] : Integrable (z ν) ν :=
  int_bound (z_measurable ν) _ (z_bound ν)

theorem score_integrable (hf : Measurable m) (hm : ∀ x, |m x| ≤ 1) :
    Integrable (fun x => z ν x * m x) ν := by
  refine int_bound ((z_measurable ν).mul hf) (1/2) fun x => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hm x)).trans (z_bound _ _)

theorem exchange (h : Monotone m) (x y : ℝ) :
    Real.sign (x-y) * m x + Real.sign (y-x) * m y = |m x - m y| := by
  rcases lt_trichotomy x y with hx|hx|hx
  · rw [sign_of_neg (sub_neg.mpr hx), sign_of_pos (sub_pos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (h hx.le))]
    ring
  · simp [hx]
  · rw [sign_of_pos (sub_pos.mpr hx), sign_of_neg (sub_neg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (h hx.le))]
    ring

theorem covariance (ν : Measure ℝ) [IsProbabilityMeasure ν] (hf : Measurable m)
    (hm : ∀ x, |m x| ≤ 1) (h : Monotone m) :
    (∫ x, z ν x * m x ∂ν) = (1/4:ℝ) * ∫ p, |m p.1 - m p.2| ∂ν.prod ν := by
  let F (p : ℝ × ℝ) := Real.sign (p.1-p.2) * m p.1
  have hi : Integrable F (ν.prod ν) := by
    refine int_bound ((measurable_sign.comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_fst)) 1 fun p => ?_
    unfold F
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm _)).trans (sign_bound _)
  have hi' : Integrable (fun p => F p.swap) (ν.prod ν) :=
    hi.swap
  have hpoint (p : ℝ × ℝ) : |m p.1 - m p.2| = F p + F p.swap := (exchange h _ _).symm
  simp_rw [hpoint]
  rw [integral_add hi hi', integral_prod_swap F, integral_prod F hi]
  have hx (x : ℝ) : z ν x * m x = (1/2:ℝ) * ∫ y, F (x,y) ∂ν := by
    simp only [z,F]
    rw [integral_mul_const]
    ring
  simp_rw [hx]
  rw [integral_const_mul]
  ring

theorem centered (ν : Measure ℝ) [IsProbabilityMeasure ν] : (∫ x, z ν x ∂ν) = 0 := by
  simpa using covariance ν (m := fun _ => 1) measurable_const (fun _ => by norm_num)
    monotone_const

end
end FVRank

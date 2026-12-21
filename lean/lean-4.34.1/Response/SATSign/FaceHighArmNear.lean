module

public import Response.SATSign.FaceHighTest
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

theorem highPriceTest_meas (t : ℕ) : Measurable (fun u:Input=>highPriceTest t u.1 u.2) :=
  highCommonK_meas.mul (highCommonV_meas.pow_const _)

theorem highPriceTest_norm (t : ℕ) (u : Input) : ‖highPriceTest t u.1 u.2‖≤1 := by
  unfold highPriceTest
  have hv : 0≤highCommonV u.1 u.2^t := pow_nonneg (highCommonV_nonneg _ _) _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (highCommonK_nonneg _ _) hv)]
  exact (mul_le_of_le_one_right (highCommonK_nonneg _ _) (pow_le_one₀
    (highCommonV_nonneg _ _) (highCommonV_le_one _ _))).trans (highCommonK_le_one _ _)

theorem highPriceTest_integrable (P Q : Law) (t : ℕ) :
    Integrable (fun u:Input=>highPriceTest t u.1 u.2) (independent P Q) :=
  Integrable.of_bound (highPriceTest_meas t).aestronglyMeasurable 1 (Eventually.of_forall (highPriceTest_norm t))

theorem highPriorCoefficient_onRight (A : Law) {P Q : Law} (hA : RegularArm A)
    (hp : RegularArm P) (hq : RegularArm Q) (t : ℕ) :
    |highPriorCoefficient A P t-highPriorCoefficient A Q t|≤
      (lawMoment A 1)*Real.sqrt (2*t+1:ℝ)*Real.sqrt (realReadDist P Q armHit) := by
  let F (a : UnitInterval) (R : Law) := ∫ b,highPriceTest t a b ∂R.toMeasure
  have hEq (R : Law) : highPriorCoefficient A R t=∫ a,F a R ∂A.toMeasure :=
    integral_prod _ (highPriceTest_integrable A R t)
  rw [hEq,hEq,← integral_sub (highPriceTest_integrable A P t).integral_prod_left
    (highPriceTest_integrable A Q t).integral_prod_left]
  have hi := (highPriceTest_integrable A P t).integral_prod_left.sub
    (highPriceTest_integrable A Q t).integral_prod_left
  let k := Real.sqrt (2*t+1:ℝ)*Real.sqrt (realReadDist P Q armHit)
  change |∫ a,F a P-F a Q ∂A.toMeasure|≤_
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae hi.abs
    ((Response.SAT.compact_int continuous_subtypeVal).mul_const k) ?_).trans_eq ?_)
  · filter_upwards [hA.1] with a ha
    change |F a P-F a Q|≤a.val*k
    simpa only [F,k,← mul_assoc] using highPriceTest_first hp hq a ha t
  · rw [integral_mul_const]
    unfold lawMoment k
    simp only [pow_one]
    ring

theorem highPriorCoefficient_onLeft (A : Law) {P Q : Law} (hA : RegularArm A)
    (hp : RegularArm P) (hq : RegularArm Q) {t : ℕ} (ht : 1≤t) :
    |highPriorCoefficient P A t-highPriorCoefficient Q A t|≤
      (2/Real.sqrt ((t:ℝ)+1))*Real.sqrt (realReadDist P Q armHit) := by
  let F (b : UnitInterval) (R : Law) := ∫ a,highPriceTest t a b ∂R.toMeasure
  have hEq (R : Law) : highPriorCoefficient R A t=∫ b,F b R ∂A.toMeasure :=
    integral_prod_symm _ (highPriceTest_integrable R A t)
  rw [hEq,hEq,← integral_sub (highPriceTest_integrable P A t).integral_prod_right
    (highPriceTest_integrable Q A t).integral_prod_right]
  have hi := (highPriceTest_integrable P A t).integral_prod_right.sub
    (highPriceTest_integrable Q A t).integral_prod_right
  let k := (2/Real.sqrt ((t:ℝ)+1))*Real.sqrt (realReadDist P Q armHit)
  change |∫ b,F b P-F b Q ∂A.toMeasure|≤k
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae hi.abs (integrable_const k) ?_).trans_eq (by simp))
  filter_upwards [hA.1] with b hb
  exact highPriceTest_second hp hq b hb ht

/-- Quantitative replacement of the two true arms against a single
surrogate in the weighted moment metric, uniformly through column 25.
One direction pays the true mean survival; the other pays only the
Möbius recentering coefficient. -/
theorem highPriorCoefficient_near {P Q : Law} (hp : RegularArm P) (hq : RegularArm Q)
    (hmean : lawMoment P 1≤31/100) {t : ℕ} (ht : 1≤t) (ht' : t≤25) :
    |highPriorCoefficient P P t-highPriorCoefficient Q Q t|≤
      (364/100)*Real.sqrt (realReadDist P Q armHit) := by
  have ha := highPriorCoefficient_onRight P hp hp hq t
  have hb := highPriorCoefficient_onLeft Q hq hp hq ht
  have H := (abs_sub_le _ (highPriorCoefficient P Q t) _).trans (add_le_add ha hb)
  have h₁ : Real.sqrt (2*t+1:ℝ)≤715/100 := by
    apply Real.sqrt_le_iff.2
    constructor
    · norm_num
    · have htr : (t:ℝ)≤25 := by exact_mod_cast ht'
      linarith
  have h₂ : (2:ℝ)/Real.sqrt ((t:ℝ)+1)≤142/100 := by
    have htr : (1:ℝ)≤t := by exact_mod_cast ht
    have hS : 0<Real.sqrt ((t:ℝ)+1) := by positivity
    apply (div_le_iff₀ hS).2
    have hR : 141/100≤Real.sqrt ((t:ℝ)+1) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      linarith
    linarith
  have h₀ : 0≤lawMoment P 1 := integral_nonneg fun u=>pow_nonneg u.property.1 _
  have hL := mul_le_mul hmean h₁ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤31/100)
  have hS : lawMoment P 1*Real.sqrt (2*t+1:ℝ)+2/Real.sqrt ((t:ℝ)+1)≤364/100 := by linarith
  exact H.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)))

end Response.SATSign

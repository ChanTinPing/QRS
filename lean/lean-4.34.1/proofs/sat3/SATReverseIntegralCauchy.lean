module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Integral Cauchy–Schwarz in the explicit squared form convenient for
probability charges. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Filter Real
namespace Response.SATModel.ReverseReport

theorem cauchy_abs_sq_integral {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {f g : A → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hF : Integrable (fun x => (f x)^2) μ) (hG : Integrable (fun x => (g x)^2) μ) :
    (∫ x,|f x| * |g x| ∂μ)^2 ≤
      (∫ x,(f x)^2 ∂μ)*(∫ x,(g x)^2 ∂μ) := by
  have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h1 : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf).mpr hF
  have h2 : MemLp g (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hg).mpr hG
  have h := integral_mul_norm_le_Lp_mul_Lq hp h1 h2
  simp only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at h
  have hh : 0 ≤ ∫ x,|f x| * |g x| ∂μ := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hq := pow_le_pow_left₀ hh h 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hq
  exact hq

theorem product_integrable_of_integrable_squares {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {f g : A → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hF : Integrable (fun x => (f x)^2) μ) (hG : Integrable (fun x => (g x)^2) μ) :
    Integrable (fun x => f x*g x) μ := by
  refine ((hF.add hG).const_mul (1/2:ℝ)).mono' (hf.mul hg) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  change |f x| * |g x| ≤ (1/2:ℝ)*(f x^2+g x^2)
  have h := sq_nonneg (|f x|-|g x|)
  nlinarith only [h,sq_abs (f x),sq_abs (g x)]

#print axioms cauchy_abs_sq_integral
end Response.SATModel.ReverseReport


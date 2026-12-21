module

public import SATReverseHellingerPath
@[expose] public section

/-! Exchange the angular integral with any genuine path counting
measure. The actual Poisson path law supplies the integrated charge;
the analytic transfer does not replace it with a different model. -/
noncomputable section
open scoped ENNReal
open Set MeasureTheory Filter Response.ER
namespace Response.SATModel.ReverseReport

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

theorem pathCharge_integral {a b B : ℝ} (hab : a<b)
    {J : Ω → ℝ} {K : Ω → ℝ → ℝ}
    (hJ : AEStronglyMeasurable J μ)
    (hK : Measurable (fun p : Ω × ℝ => K p.1 p.2))
    (hn : ∀ z t,0≤K z t) (h0 : ∀ᵐ z ∂μ,0≤J z)
    (hF : ∀ᵐ z ∂μ,J z ≤ (b-a)*∫ t in a..b,K z t)
    (hi : ∀ᵐ t ∂volume.restrict (Ioc a b), Integrable (fun z => K z t) μ)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioc a b), (∫ z,K z t ∂μ)≤B)
    :
    Integrable J μ ∧ (∫ z,J z ∂μ)≤(b-a)^2*B := by
  let ν := volume.restrict (Ioc a b)
  let _ : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hki : Integrable (fun p : ℝ × Ω => K p.2 p.1) (ν.prod μ) := by
    refine ⟨(hK.comp measurable_swap).aestronglyMeasurable,?_⟩
    have hm : Measurable (fun p : ℝ × Ω => K p.2 p.1) := hK.comp measurable_swap
    rw [hasFiniteIntegral_def,lintegral_prod _ hm.eNorm.aemeasurable]
    have hν : ∀ᵐ t ∂ν,(∫⁻ z,‖K z t‖ₑ ∂μ)≤ENNReal.ofReal B := by
      filter_upwards [hi,hbound] with t ht hbt
      simp_rw [Real.eNorm_eq_ofReal (hn _ _)]
      rw [← ofReal_integral_eq_lintegral_ofReal ht (Eventually.of_forall fun z => hn z t)]
      exact ENNReal.ofReal_le_ofReal hbt
    refine (lintegral_mono_ae hν).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hki' : Integrable (fun p : Ω × ℝ => K p.1 p.2) (μ.prod ν) := by
    exact hki.swap
  have hInner : Integrable (fun z => ∫ t,K z t ∂ν) μ := hki'.integral_prod_left
  have hJ' : Integrable J μ := by
    refine (hInner.const_mul (b-a)).mono' hJ ?_
    filter_upwards [h0,hF] with z hz h1
    rw [Real.norm_of_nonneg hz]
    simpa only [intervalIntegral.integral_of_le hab.le] using h1
  have h := integral_mono_ae hJ' (hInner.const_mul (b-a)) (hF.mono fun z hz => by
    simpa only [intervalIntegral.integral_of_le hab.le] using hz)
  rw [integral_const_mul,integral_integral_swap hki'] at h
  refine ⟨hJ',h.trans ?_⟩
  have hkk : Integrable (fun t => ∫ z,K z t ∂μ) ν := hki.integral_prod_left
  have hbnd := integral_mono_ae hkk (integrable_const B) hbound
  have hνReal : ν.real univ = b-a := by
    unfold ν
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [integral_const,hνReal,smul_eq_mul] at hbnd
  have hh := mul_le_mul_of_nonneg_left hbnd (sub_nonneg.mpr hab.le)
  simpa only [pow_two,mul_assoc] using hh

#print axioms pathCharge_integral
end Response.SATModel.ReverseReport


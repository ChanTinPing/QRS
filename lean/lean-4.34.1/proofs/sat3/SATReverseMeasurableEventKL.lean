module

public import SATReverseMeasurableKLHistory
public import SATReverseContinuousHellinger
@[expose] public section

/-! A fixed measurable event can be read after the measurable
history KL comparison. No countable support of the posterior vector
or interchange of total variation and a path sum is used. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter ProbabilityTheory InformationTheory Real
namespace Response.SATModel.ReverseReport

theorem square_root_le_klFun {x : ℝ} (hx : 0≤x) : (√x-1)^2≤klFun x := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h,klFun]
  · let u := √x
    have hu : 0<u := Real.sqrt_pos.2 h
    have hu2 : u*u=x := Real.mul_self_sqrt hx
    have hlog : Real.log x=2*Real.log u := by
      rw [← hu2,Real.log_mul hu.ne' hu.ne',two_mul]
    have he : klFun x-(√x-1)^2 = 2*u*klFun u := by
      unfold klFun
      rw [hlog]
      change x*(2*log u)+1-x-(u-1)^2=_
      rw [← hu2]
      ring
    exact sub_nonneg.mp (he ▸ mul_nonneg (by positivity) (klFun_nonneg hu.le))

theorem measurable_event_kl
    {A : Type*} [MeasurableSpace A] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set A}
    (hK : klDiv μ ν≠∞) :
    |μ.real s-ν.real s|^2 ≤ 4*(klDiv μ ν).toReal := by
  obtain ⟨hAC,hInt⟩ := klDiv_ne_top_iff.mp hK
  let r : A→ℝ := fun x => (μ.rnDeriv ν x).toReal
  let u : A→ℝ := fun x => √(r x)
  have hrM : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr : Integrable r ν :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (ν:=ν)
      (s:=Set.univ) (measure_ne_top μ _))
  have huM : Measurable u := Real.continuous_sqrt.measurable.comp hrM
  have hU (x : A) : (u x)^2=r x := Real.sq_sqrt ENNReal.toReal_nonneg
  have hU2 : Integrable (fun x => (u x)^2) ν := by simpa only [hU] using hr
  have hr1 : (∫ x,r x ∂ν)=1 := by rw [Measure.integral_toReal_rnDeriv hAC]; simp
  have h1 : Integrable (fun _ : A => (1:ℝ)) ν := integrable_const _
  have HH := unnormalized_hellinger_integral huM.aestronglyMeasurable
    (measurable_const (a:= (1:ℝ))).aestronglyMeasurable hU2
    (by simp)
    (by simpa only [hU,hr1] using (zero_lt_one (α:=ℝ)))
    (by simp)
  simp only [hU,hr1,one_pow,integral_const,probReal_univ,smul_eq_mul,one_mul,div_one] at HH
  have hiH : Integrable (fun x => (u x-1)^2) ν := by
    have h := integral_square_offset huM.aestronglyMeasurable
      (measurable_const (a:= (1:ℝ))).aestronglyMeasurable hU2
      (by simp) (-1) (by norm_num)
    simpa only [mul_one,sub_eq_add_neg] using h.1
  have hql := (integrable_klFun_rnDeriv_iff hAC).2 hInt
  have hk : ∫ x,(u x-1)^2 ∂ν ≤ (klDiv μ ν).toReal := by
    rw [toReal_klDiv_eq_integral_klFun hAC]
    exact integral_mono hiH hql (fun x => square_root_le_klFun (show 0≤r x from
      ENNReal.toReal_nonneg))
  have hObs :
      |μ.real s-ν.real s|≤∫ x,|r x-1| ∂ν := by
    have he : μ.real s-ν.real s=∫ x in s,r x-1 ∂ν := by
      rw [integral_sub hr.integrableOn h1.integrableOn,Measure.setIntegral_toReal_rnDeriv hAC,
        setIntegral_const,smul_eq_mul,mul_one]
    rw [he]
    calc _ ≤ ∫ x in s, |r x-1| ∂ν := by
             simpa only [Real.norm_eq_abs] using
               (norm_integral_le_integral_norm (μ:=ν.restrict s) (fun x => r x-1))
         _ ≤ _ := setIntegral_le_integral (hr.sub h1).abs
           (Eventually.of_forall fun _ => abs_nonneg _)
  have hCore := (pow_le_pow_left₀ (abs_nonneg _) hObs 2)
  have hPaid := HH.trans hk
  nlinarith only [hCore,hPaid]

#print axioms square_root_le_klFun
#print axioms measurable_event_kl
end Response.SATModel.ReverseReport


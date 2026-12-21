module

public import SATReverseContinuousKL
public import SATReverseMeasurableEventKL
@[expose] public section

/-! The analytic selected relative-entropy price is precisely the
measured KL charged by an actual history step. Fixed positive
profiles include the reciprocal SAT cavity likelihoods. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter ProbabilityTheory InformationTheory Real
namespace Response.SATModel.ReverseReport

def paidPositiveTilt {A : Type*} [MeasurableSpace A] (μ : Measure A) (f : A→ℝ) (F : ℝ) : Measure A :=
  μ.withDensity (fun x => ENNReal.ofReal (f x/F))

theorem paidPositiveTilt_probability {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {f : A→ℝ} (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ,0≤f x)
    {F : ℝ} (hF : 0<F) (hFμ : (∫ x,f x ∂μ)=F) :
    IsProbabilityMeasure (paidPositiveTilt μ f F) := by
  constructor
  unfold paidPositiveTilt
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.div_const F)
      (hn.mono fun x hx => div_nonneg hx hF.le),
    integral_div,hFμ,div_self hF.ne',ENNReal.ofReal_one]

theorem measured_paidRelativeEntropy_eq {A : Type*} [MeasurableSpace A]
    (μ : Measure A) {f g : A→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfp : ∀ x,0<f x) (hgp : ∀ x,0<g x)
    (hQ : Integrable (fun x => f x^2/g x) μ)
    {F G : ℝ} (hF : 0<F) (hG : 0<G)
    (hFm : (∫ x,f x ∂μ)=F) (hGm : (∫ x,g x ∂μ)=G) :
    ENNReal.ofReal F * klDiv (paidPositiveTilt μ f F) (paidPositiveTilt μ g G) =
      ENNReal.ofReal (∫ x,paidRelativeDensity (f x) (g x) F G ∂μ) := by
  let P := paidPositiveTilt μ f F
  let Q := paidPositiveTilt μ g G
  let r := fun x => f x*G/(g x*F)
  have hA (x : A) : 0<r x := div_pos (mul_pos (hfp x) hG) (mul_pos (hgp x) hF)
  have hcond : Measurable r := (hf.mul measurable_const).div (hg.mul measurable_const)
  have hdenf : Measurable (fun x => ENNReal.ofReal (f x/F)) :=
    (hf.div_const _).ennreal_ofReal
  have hdeng : Measurable (fun x => ENNReal.ofReal (g x/G)) :=
    (hg.div_const _).ennreal_ofReal
  let : IsProbabilityMeasure P := paidPositiveTilt_probability μ hfi (.of_forall fun x => (hfp x).le) hF hFm
  let : IsProbabilityMeasure Q := paidPositiveTilt_probability μ hgi (.of_forall fun x => (hgp x).le) hG hGm
  have he : Q.withDensity (fun x => ENNReal.ofReal (r x))=P := by
    unfold Q P paidPositiveTilt
    rw [← withDensity_mul μ hdeng hcond.ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (div_nonneg (hgp x).le hG.le)]
    congr 1
    dsimp [r]
    field_simp [(hgp x).ne',hF.ne',hG.ne']
  have hr : P.rnDeriv Q =ᵐ[Q] fun x=>ENNReal.ofReal (r x) := by
    rw [← he]
    exact Measure.rnDeriv_withDensity Q hcond.ennreal_ofReal
  have hAC : P ≪ Q := he ▸ withDensity_absolutelyContinuous Q _
  have hFr := klDiv_eq_lintegral_klFun_of_ac hAC
  change ENNReal.ofReal F * klDiv P Q = _
  rw [hFr,lintegral_congr_ae (hr.mono (fun x hx => by
    rw [hx,ENNReal.toReal_ofReal (hA x).le]))]
  change ENNReal.ofReal F *
    (∫⁻ x,ENNReal.ofReal (klFun (r x)) ∂μ.withDensity (fun x => ENNReal.ofReal (g x/G)))=_
  have hklMeas : Measurable (fun x => ENNReal.ofReal (klFun (r x))) :=
    (measurable_klFun.comp hcond).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul μ hdeng hklMeas]
  let V := fun x => (g x/G)*klFun (r x)
  have hVm : Measurable V := (hg.div_const _).mul (measurable_klFun.comp hcond)
  have hV0 (x : A) : 0≤V x := mul_nonneg (div_nonneg (hgp x).le hG.le) (klFun_nonneg (hA x).le)
  have hV (x : A) : V x = (paidRelativeDensity (f x) (g x) F G+(F/G)*g x-f x)/F := by
    rw [show V x=(g x/G)*(r x*log (r x)+1-r x) from rfl]
    have hgR : g x/G*r x=f x/F := by
      dsimp [r]
      field_simp [(hgp x).ne',hF.ne',hG.ne']
    rw [mul_sub,mul_add,← mul_assoc,hgR,mul_one]
    change f x/F*log (r x)+g x/G-f x/F=_
    change f x/F*log (r x)+g x/G-f x/F=(f x*log (r x)+(F/G)*g x-f x)/F
    field_simp [hF.ne',hG.ne']
  have hPriceI : Integrable (fun x => paidRelativeDensity (f x) (g x) F G) μ := by
    have hSm : Measurable (fun x => paidRelativeDensity (f x) (g x) F G) :=
      hf.mul hcond.log
    refine ((hQ.const_mul (G/F)).add (hgi.const_mul (F/G))).mono' hSm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hh := paidRelativeDensity_bounds (hfp x) (hgp x) hF hG
    have hq : 0≤G/F*(f x^2/g x) :=
      mul_nonneg (div_nonneg hG.le hF.le) (div_nonneg (sq_nonneg _) (hgp x).le)
    have hy : 0≤F/G*g x := mul_nonneg (div_nonneg hF.le hG.le) (hgp x).le
    rw [Real.norm_eq_abs]
    change |paidRelativeDensity (f x) (g x) F G|≤G/F*(f x^2/g x)+F/G*g x
    exact abs_le.mpr ⟨by linarith only [hh.1,hq,(hfp x).le],
      by linarith only [hh.2,hy,(hfp x).le]⟩
  have hVeq : V = fun x => (paidRelativeDensity (f x) (g x) F G+(F/G)*g x-f x)/F :=
    funext hV
  have hVi : Integrable V μ := by
    rw [hVeq]
    exact ((hPriceI.add (hgi.const_mul _)).sub hfi).div_const _
  have hVint : F*(∫ x,V x ∂μ)=∫ x,paidRelativeDensity (f x) (g x) F G ∂μ := by
    have hPlus : Integrable (fun x => paidRelativeDensity (f x) (g x) F G+(F/G)*g x) μ :=
      hPriceI.add (hgi.const_mul _)
    rw [hVeq,integral_div,integral_sub hPlus hfi,
      integral_add hPriceI (hgi.const_mul _),integral_const_mul,hFm,hGm]
    field_simp [hF.ne',hG.ne']
    ring
  have hE : (fun x => ENNReal.ofReal (g x/G)*ENNReal.ofReal (klFun (r x))) =
      fun x => ENNReal.ofReal (V x) := by
    funext x
    exact (ENNReal.ofReal_mul (div_nonneg (hgp x).le hG.le)).symm
  change ENNReal.ofReal F*(∫⁻ x,ENNReal.ofReal (g x/G)*ENNReal.ofReal (klFun (r x)) ∂μ)=_
  rw [hE,← ofReal_integral_eq_lintegral_ofReal hVi (.of_forall hV0),← ENNReal.ofReal_mul hF.le,hVint]

#print axioms paidPositiveTilt_probability
#print axioms measured_paidRelativeEntropy_eq
end Response.SATModel.ReverseReport


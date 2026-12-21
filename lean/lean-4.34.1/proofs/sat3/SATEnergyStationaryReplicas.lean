module

public import SATEnergyMeasuredPoisson
@[expose] public section

/-! The squared stationary leaf influence is a true two-replica variance
quantity. This scalar product-law identity is the base of the Efron--Stein
argument; it uses independent copies of the same prior, not a coupling
chosen after seeing a successful clause. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem boundedSq_integrable (f : Ω → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x,‖f x‖≤K) : Integrable (fun x => (f x)^2) μ := by
  refine (integrable_const (K^2)).mono' (hf.pow_const _).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (f x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hK x) _

omit [IsProbabilityMeasure μ] in
theorem integral_sub_add_real (a b c : Ω → ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    (∫ x,a x-b x+c x ∂μ)=((∫ x,a x ∂μ)-(∫ x,b x ∂μ))+(∫ x,c x ∂μ) := by
  calc
    _ = (∫ x,a x-b x ∂μ)+(∫ x,c x ∂μ) := integral_add' (ha.sub hb) hc
    _ = _ := congrArg (fun t : ℝ => t+(∫ x,c x ∂μ)) (integral_sub ha hb)

theorem scalar_variance_integral (f : Ω → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x,‖f x‖≤K) :
    (∫ x,(f x-(∫ y,f y ∂μ))^2 ∂μ) = (∫ x,(f x)^2 ∂μ)-(∫ y,f y ∂μ)^2 := by
  let m := ∫ y,f y ∂μ
  have hi : Integrable f μ := (integrable_const K).mono' hf.aestronglyMeasurable (.of_forall hK)
  have hs := boundedSq_integrable μ f hf hK
  change (∫ x,(f x-m)^2 ∂μ)=_
  simp_rw [show ∀ x,(f x-m)^2=(f x)^2-(2*m)*f x+m^2 from fun x => by ring]
  rw [integral_sub_add_real μ (fun x => (f x)^2) (fun x => (2*m)*f x) (fun _ => m^2)
    hs (hi.const_mul (2*m)) (integrable_const _),integral_const_mul,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ x,(f x)^2 ∂μ)-(2*m)*m+m^2=(∫ x,(f x)^2 ∂μ)-m^2
  ring

theorem scalar_variance_twoCopies (f : Ω → ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x,‖f x‖≤K) :
    (∫ p,(f p.1-f p.2)^2 ∂μ.prod μ) = 2*(∫ x,(f x-(∫ y,f y ∂μ))^2 ∂μ) := by
  have hi : Integrable f μ := (integrable_const K).mono' hf.aestronglyMeasurable (.of_forall hK)
  have hs := boundedSq_integrable μ f hf hK
  let fg := fun p : Ω×Ω => f p.1-f p.2
  have hfg : ∀ p,‖fg p‖≤K+K := fun p => (norm_sub_le _ _).trans (add_le_add (hK p.1) (hK p.2))
  have hi' : Integrable (fun p => (fg p)^2) (μ.prod μ) :=
    boundedSq_integrable (μ.prod μ) fg ((hf.comp measurable_fst).sub (hf.comp measurable_snd)) hfg
  rw [scalar_variance_integral μ f hf hK,integral_prod _ hi']
  have he (x : Ω) :
      (∫ y,(f x-f y)^2 ∂μ)=(f x)^2-(2*f x)*(∫ y,f y ∂μ)+(∫ y,(f y)^2 ∂μ) := by
    simp_rw [show ∀ y,(f x-f y)^2=(f x)^2-(2*f x)*f y+(f y)^2 from fun y => by ring]
    rw [integral_sub_add_real μ (fun _ => (f x)^2) (fun y => (2*f x)*f y) (fun y => (f y)^2)
      (integrable_const _) (hi.const_mul (2*f x)) hs,integral_const_mul,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ x,(∫ y,(f x-f y)^2 ∂μ) ∂μ)=_
  simp only [he]
  simp_rw [show ∀ x,(2*f x)*(∫ y,f y ∂μ) = (2*(∫ y,f y ∂μ))*f x from fun x => by ring]
  let m := ∫ y,f y ∂μ
  let m2 := ∫ y,(f y)^2 ∂μ
  change (∫ x,(f x)^2-(2*m)*f x+m2 ∂μ)=2*(m2-m^2)
  rw [integral_sub_add_real μ (fun x => (f x)^2) (fun x => (2*m)*f x) (fun _ => m2)
    hs (hi.const_mul (2*m)) (integrable_const _),integral_const_mul,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  ring

#print axioms scalar_variance_integral
#print axioms scalar_variance_twoCopies
end Response.SATModel.EnergyBridge
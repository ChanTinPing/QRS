module

public import SATReverseWholeRecordCavity
public import SATReverseTrueClauseForward
public import SATReverseClauseStep
public import SATReverseActualCommonZero
@[expose] public section

/-! Identify the entire actual selected fibre law with the same
real likelihood used in the paid KL bound; reciprocal normalization
is not silently changed between the two calls. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Set Filter InformationTheory ProbabilityTheory
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem normLaw_realLikelihood_eq_paid {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {f : A→ℝ} (hf : Measurable f) (hI : Integrable f μ) (h0 : 0≤ᵐ[μ] f)
    (hP : 0<∫ x,f x ∂μ) :
    normLaw (μ.withDensity (fun x=>ENNReal.ofReal (f x))) =
      paidPositiveTilt μ f (∫ x,f x ∂μ) := by
  let F := ∫ x,f x ∂μ
  rw [normLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI h0]
  change (ENNReal.ofReal F)⁻¹ • μ.withDensity (fun x=>ENNReal.ofReal (f x))=paidPositiveTilt μ f F
  rw [← withDensity_smul _ hf.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm,ENNReal.ofReal_mul' (inv_nonneg.mpr hP.le),
    ENNReal.ofReal_inv_of_pos hP]

def interiorized {A : Type*} (x : A→ℝ) (p : A) : InteriorField :=
  if h : x p∈Ico 0 1 then ⟨x p,h⟩ else ⟨0,le_rfl,zero_lt_one⟩

theorem interiorized_measurable {A : Type*} [MeasurableSpace A] {x : A→ℝ}
    (hx : Measurable x) : Measurable (interiorized x) := by
  have e (p : A) : (interiorized x p).val=(if x p∈Ico 0 1 then x p else 0) := by
    by_cases h : x p∈Ico 0 1 <;> simp [interiorized,h]
  have hv : Measurable (fun p => (interiorized x p).val) := by
    simp_rw [e]
    exact Measurable.ite (measurableSet_Ico.preimage hx) hx measurable_const
  exact hv.subtype_mk

theorem interiorized_eq {A : Type*} {x : A→ℝ} {p : A} (hp : x p∈Ico 0 1) :
    (interiorized x p).val=x p := by simp [interiorized,hp]

def reciprocalFibre {A B : Type*} [MeasurableSpace B] (ν : Measure B) (x : A→ℝ) (y : B→ℝ) (a : A) :
    ℝ≥0∞ := ∫⁻ b,(ENNReal.ofReal (1-x a*y b))⁻¹ ∂ν

theorem reciprocalFibre_ae_real {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ξ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν]
    {x : A→ℝ} {y : B→ℝ} (hy : Measurable y) (hx : ∀ᵐ a ∂ξ,x a∈Ico 0 1)
    (hY : ∀ᵐ b ∂ν,y b∈Icc 0 1) :
    reciprocalFibre ν x y =ᵐ[ξ] fun a=>ENNReal.ofReal (meanCompatCavity ν y (interiorized x a)) := by
  filter_upwards [hx] with a ha
  have hδ : 0<1-x a := sub_pos.mpr ha.2
  have he : x a≤1-(1-x a) := by linarith
  have hI := compat_integrable ν y hy hY hδ ha.1 he
  have hP : ∀ᵐ b ∂ν, 0<1-x a*y b := hY.mono fun b hb=>
    sub_pos.mpr ((mul_le_of_le_one_right ha.1 hb.2).trans_lt ha.2)
  change reciprocalFibre ν x y a=ENNReal.ofReal (∫ b,compat (interiorized x a).val (y b) ∂ν)
  rw [interiorized_eq ha,ofReal_integral_eq_lintegral_ofReal hI
    (hP.mono fun _ h=>inv_nonneg.mpr h.le)]
  apply lintegral_congr_ae
  filter_upwards [hP] with b hb
  exact (ENNReal.ofReal_inv_of_pos hb).symm

theorem reciprocalFibre_normalized_eq_paid {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ξ : Measure A) [IsProbabilityMeasure ξ] (ν : Measure B) [IsProbabilityMeasure ν]
    {x : A→ℝ} {y : B→ℝ} (hxM : Measurable x) (hy : Measurable y)
    (hx : ∀ᵐ a ∂ξ,x a∈Ico 0 1) (hY : ∀ᵐ b ∂ν,y b∈Icc 0 1)
    (hI : Integrable (fieldInverse ∘ interiorized x) ξ) :
    let f := meanCompatCavity ν y ∘ interiorized x
    normLaw (ξ.withDensity (reciprocalFibre ν x y))=paidPositiveTilt ξ f (∫ a,f a ∂ξ) := by
  let f := meanCompatCavity ν y ∘ interiorized x
  have hf : Measurable f := (meanCompatCavity_measurable ν y hy).comp (interiorized_measurable hxM)
  have hB (a : A) : f a∈Icc 1 (fieldInverse (interiorized x a)) :=
    meanCompatCavity_bounds ν y hy hY (interiorized x a)
  have hfI : Integrable f ξ := hI.mono' hf.aestronglyMeasurable
    (.of_forall fun a=>by rw [Real.norm_of_nonneg (zero_le_one.trans (hB a).1)]; exact (hB a).2)
  have hF : 0<∫ a,f a ∂ξ := by
    have h := integral_mono (integrable_const 1) hfI (fun a=>(hB a).1)
    simp at h
    exact zero_lt_one.trans_le h
  have he : ξ.withDensity (reciprocalFibre ν x y)=ξ.withDensity (fun a=>ENNReal.ofReal (f a)) :=
    withDensity_congr_ae (reciprocalFibre_ae_real ξ ν hy hx hY)
  rw [he]
  exact normLaw_realLikelihood_eq_paid ξ hf hfI (.of_forall fun a=>zero_le_one.trans (hB a).1) hF

#print axioms reciprocalFibre_ae_real
#print axioms reciprocalFibre_normalized_eq_paid
end Response.SATModel.ReverseReport


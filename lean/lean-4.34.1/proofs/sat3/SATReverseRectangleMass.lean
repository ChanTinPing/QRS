module

public import SATReverseReciprocalRealConnector
public import SATReverseFixedCavityDisintegration
@[expose] public section

/-! A literal positive side-cell pays exactly both cavity masses
times the *same* real normalizer used in the selected KL. This
is the socket normalization that cancels in (6)--(7), before
any sum over labels, directions, or paths. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Set Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport

theorem cond_event_restore {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    {s : Set A} (hs : μ s≠0) : μ s • ProbabilityTheory.cond μ s=μ.restrict s := by
  rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel hs (measure_ne_top _ _),one_smul]

theorem paid_product_rectangle_actual_mass {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : μ s≠0) (hT : ν t≠0) {r : A×B→ℝ≥0∞} (hr : Measurable r) :
    ((μ.prod ν).withDensity r) (s×ˢt) =
      μ s * ν t * (∫⁻ a,∫⁻ b,r (a,b) ∂ProbabilityTheory.cond ν t ∂ProbabilityTheory.cond μ s) := by
  rw [withDensity_apply _ (hs.prod ht),← Measure.prod_restrict,lintegral_prod _ hr.aemeasurable]
  rw [← cond_event_restore ν hT,← cond_event_restore μ hS]
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul']
  · ac_rfl
  · exact measure_ne_top _ _

theorem reciprocal_product_rectangle_actual_mass {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hS : μ s≠0) (hT : ν t≠0)
    {x : A→ℝ} {y : B→ℝ} (hxM : Measurable x) (hy : Measurable y)
    (hx : ∀ᵐ a ∂μ,x a∈Ico 0 1) (hY : ∀ᵐ b ∂ν,y b∈Icc 0 1)
    (hI : Integrable (fieldInverse ∘ interiorized x) (ProbabilityTheory.cond μ s)) :
    let ξ := ProbabilityTheory.cond μ s
    let ζ := ProbabilityTheory.cond ν t
    let f := meanCompatCavity ζ y ∘ interiorized x
    ((μ.prod ν).withDensity (fun p=>(ENNReal.ofReal (1-x p.1*y p.2))⁻¹)) (s×ˢt) =
      μ s * ν t * ENNReal.ofReal (∫ a,f a ∂ξ) := by
  let ξ := ProbabilityTheory.cond μ s
  let ζ := ProbabilityTheory.cond ν t
  let _ : IsProbabilityMeasure ζ := cond_isProbabilityMeasure hT
  let f := meanCompatCavity ζ y ∘ interiorized x
  let r := fun p : A×B=>(ENNReal.ofReal (1-x p.1*y p.2))⁻¹
  have hr : Measurable r := by unfold r; fun_prop
  have hX := (ProbabilityTheory.cond_absolutelyContinuous (μ:=μ) (s:=s)).ae_le hx
  have hZ := (ProbabilityTheory.cond_absolutelyContinuous (μ:=ν) (s:=t)).ae_le hY
  have hB (a : A) : f a∈Icc 1 (fieldInverse (interiorized x a)) :=
    meanCompatCavity_bounds ζ y hy hZ (interiorized x a)
  have hf : Measurable f := (meanCompatCavity_measurable ζ y hy).comp (interiorized_measurable hxM)
  have hfI : Integrable f ξ := hI.mono' hf.aestronglyMeasurable (.of_forall fun a=>by
    rw [Real.norm_of_nonneg (zero_le_one.trans (hB a).1)]
    exact (hB a).2)
  dsimp only
  rw [paid_product_rectangle_actual_mass μ ν hs ht hS hT hr]
  change μ s*ν t*(∫⁻ a,reciprocalFibre ζ x y a ∂ξ)=_
  rw [lintegral_congr_ae (reciprocalFibre_ae_real ξ ζ hy hX hZ)]
  change μ s*ν t*(∫⁻ a,ENNReal.ofReal (f a) ∂ξ)=μ s*ν t*ENNReal.ofReal (∫ a,f a ∂ξ)
  rw [← ofReal_integral_eq_lintegral_ofReal hfI (.of_forall fun a=>zero_le_one.trans (hB a).1)]

#print axioms paid_product_rectangle_actual_mass
#print axioms reciprocal_product_rectangle_actual_mass
end Response.SATModel.ReverseReport


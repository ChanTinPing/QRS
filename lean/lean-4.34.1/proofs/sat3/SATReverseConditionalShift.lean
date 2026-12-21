module

public import SATReverseUniformExcess
public import SATReverseActualRefreshAverage
@[expose] public section

/-! Transfer a price depending on a full forward record through
the same observable fibre. This identity does not replace the
whole star by its conditional mean under a second sampling law. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {A I : Type*} [MeasurableSpace A] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    (μ : Measure A) [IsProbabilityMeasure μ] {L : A → I}

theorem fibre_shift (hL : Measurable L) (W : I → ℝ≥0∞)
    {f : A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, W (L x) * (∫⁻ y,f y ∂ProbabilityTheory.cond μ (L ⁻¹' {L x})) ∂μ) =
       ∫⁻ x,W (L x) * f x ∂μ := by
  let Q := fun i => ProbabilityTheory.cond μ (L ⁻¹' {i})
  suffices h : ∀ ν : Measure A,
      Measure.sum (fun i=>μ (L ⁻¹' {i}) • Q i) = ν →
      (∫⁻ x,W (L x) * (∫⁻ y,f y ∂Q (L x)) ∂ν) = ∫⁻ x,W (L x)*f x ∂ν from
    h μ (measure_smul_cond_countable μ hL)
  rintro _ rfl
  rw [lintegral_sum_measure,lintegral_sum_measure]
  refine tsum_congr (fun i=>?_ )
  rw [lintegral_smul_measure,lintegral_smul_measure]
  by_cases hi : μ (L ⁻¹' {i})=0
  · simp [hi]
  let _ : IsProbabilityMeasure (Q i) := cond_isProbabilityMeasure hi
  have he : ∀ᵐ x ∂Q i,L x=i := ae_cond_mem ((measurableSet_singleton i).preimage hL)
  have h₁ : (∫⁻ x,W (L x) * (∫⁻ y,f y ∂Q (L x)) ∂Q i) =
      ∫⁻ _x,W i * (∫⁻ y,f y ∂Q i) ∂Q i := by
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have h₂ : (∫⁻ x,W (L x) * f x ∂Q i) = ∫⁻ x,W i * f x ∂Q i := by
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [h₁,h₂,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ hf]

theorem coarse_shift (hL : Measurable L) {W : I → ℝ≥0∞} {M : ℝ≥0∞} (hW : ∀ i,W i ≤ M)
    (D B : I → ℝ≥0∞) {f : A → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ i,D i ≤ (∫⁻ y,f y ∂ProbabilityTheory.cond μ (L ⁻¹' {i})) + B i) :
    (∫⁻ x,W (L x) * D (L x) ∂μ) ≤ (∫⁻ x,W (L x) * f x ∂μ) + M * ∫⁻ x,B (L x) ∂μ := by
  let Z := fun i=>W i * (∫⁻ y,f y ∂ProbabilityTheory.cond μ (L ⁻¹' {i}))
  have hz : Measurable (fun x=>Z (L x)) := (measurable_of_countable Z).comp hL
  have hb : Measurable (fun x=>B (L x)) := (measurable_of_countable B).comp hL
  rw [←fibre_shift μ hL W hf,←lintegral_const_mul _ hb,←lintegral_add_left hz]
  apply lintegral_mono
  intro x
  refine (mul_le_mul_right (h (L x)) _).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_left (hW _) _)

#print axioms fibre_shift
#print axioms coarse_shift
end Response.SATModel.ReverseReport

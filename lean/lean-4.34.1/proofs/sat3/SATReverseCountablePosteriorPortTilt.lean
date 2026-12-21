module

public import SATReverseCountablePosteriorCompact
@[expose] public section

/-! The actual positive-symbol size bias q_j/p_j is continuous in
the weak posterior law. No fixed lower bound on the masses of all
symbols is needed, and zero-mass early indices require no normalization. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology
open Set Filter MeasureTheory
namespace Response.SATModel.ReverseReport

variable {J I : Type*} [Countable J]

def posteriorBarycentre (γ : Measure (CompactPosterior J)) (j : J) : ℝ≥0∞ :=
  ∫⁻ q,(compactPosteriorCoeff j q : ℝ≥0∞) ∂γ

def posteriorPortTilt (γ : Measure (CompactPosterior J)) (j : J) : Measure (CompactPosterior J) :=
  γ.withDensity (fun q=>(compactPosteriorCoeff j q : ℝ≥0∞)/posteriorBarycentre γ j)

omit [Countable J] in
theorem compactPosteriorCoeff_le_one (j : J) (q : CompactPosterior J) :
    (compactPosteriorCoeff j q : ℝ≥0∞)≤1 := by
  change ENNReal.ofReal (q.val j : ℝ)≤1
  exact (ENNReal.ofReal_le_ofReal (q.val j).2.2).trans_eq ENNReal.ofReal_one

omit [Countable J] in
theorem posteriorBarycentre_le_one (γ : Measure (CompactPosterior J)) [IsProbabilityMeasure γ] (j : J) :
    posteriorBarycentre γ j≤1 := by
  exact (lintegral_mono (compactPosteriorCoeff_le_one j)).trans_eq (by simp)

theorem posteriorPortTilt_read (γ : Measure (CompactPosterior J)) (j : J)
    (f : C(CompactPosterior J,ℝ≥0)) :
    (∫⁻ q,(f q : ℝ≥0∞) ∂posteriorPortTilt γ j) =
      (∫⁻ q,((compactPosteriorCoeff j*f) q : ℝ≥0∞) ∂γ)/posteriorBarycentre γ j := by
  have hf : Measurable (fun q => (f q : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hj : Measurable (fun q => (compactPosteriorCoeff j q : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable
  let p := posteriorBarycentre γ j
  have hz : Measurable (fun q=>(compactPosteriorCoeff j q : ℝ≥0∞)/p) :=
    hj.div (measurable_const (a:=p))
  change (∫⁻ q,(f q : ℝ≥0∞) ∂γ.withDensity fun q=>(compactPosteriorCoeff j q : ℝ≥0∞)/p)=_
  rw [lintegral_withDensity_eq_lintegral_mul γ hz hf]
  change (∫⁻ q,((compactPosteriorCoeff j q : ℝ≥0∞)/p)*(f q : ℝ≥0∞) ∂γ) =
    (∫⁻ q,((compactPosteriorCoeff j*f) q : ℝ≥0∞) ∂γ)/p
  simp only [mul_apply,ENNReal.coe_mul,div_eq_mul_inv]
  have he (q : CompactPosterior J) :
      (compactPosteriorCoeff j q : ℝ≥0∞)*p⁻¹*(f q : ℝ≥0∞) =
      ((compactPosteriorCoeff j q : ℝ≥0∞)*(f q : ℝ≥0∞))*p⁻¹ := by ac_rfl
  simp_rw [he]
  exact lintegral_mul_const'' _ (hj.mul hf).aemeasurable

theorem posteriorPortTilt_probability (γ : Measure (CompactPosterior J)) [IsProbabilityMeasure γ]
    (j : J) (hj : posteriorBarycentre γ j≠0) :
    IsProbabilityMeasure (posteriorPortTilt γ j) := by
  constructor
  have htop : posteriorBarycentre γ j≠∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (posteriorBarycentre_le_one γ j)
  have h := posteriorPortTilt_read γ j (1 : C(CompactPosterior J,ℝ≥0))
  rw [mul_one] at h
  simp only [one_apply,ENNReal.coe_one,lintegral_one] at h
  exact h.trans (ENNReal.div_self hj htop)

theorem posteriorPortTilt_read_tendsto (F : Filter I)
    (Γ : I→ProbabilityMeasure (CompactPosterior J)) (Γ₀ : ProbabilityMeasure (CompactPosterior J))
    (hΓ : Tendsto Γ F (𝓝 Γ₀)) (j : J)
    (hj : posteriorBarycentre (Γ₀ : Measure _) j≠0) (f : C(CompactPosterior J,ℝ≥0)) :
    Tendsto (fun i=>∫⁻ q,(f q : ℝ≥0∞) ∂posteriorPortTilt (Γ i : Measure _) j) F
      (𝓝 (∫⁻ q,(f q : ℝ≥0∞) ∂posteriorPortTilt (Γ₀ : Measure _) j)) := by
  simp only [posteriorPortTilt_read]
  have hNum := (ProbabilityMeasure.continuous_lintegral_continuousMap
    (compactPosteriorCoeff j*f)).continuousAt.tendsto.comp hΓ
  have hDen := (ProbabilityMeasure.continuous_lintegral_continuousMap
    (compactPosteriorCoeff j)).continuousAt.tendsto.comp hΓ
  have hjt : posteriorBarycentre (Γ₀ : Measure _) j≠∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (posteriorBarycentre_le_one _ j)
  exact ENNReal.Tendsto.div hNum (Or.inr hj) hDen (Or.inl hjt)

#print axioms posteriorPortTilt_probability
#print axioms posteriorPortTilt_read_tendsto
end Response.SATModel.ReverseReport


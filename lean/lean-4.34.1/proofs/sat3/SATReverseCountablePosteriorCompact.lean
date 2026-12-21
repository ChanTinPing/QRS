module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UnitInterval
@[expose] public section

/-! XXVI §5: compactify only the countable posterior coordinates.
A limit can a priori lose mass to infinity, but a preserved probability
barycentre forces that possible loss to be zero almost surely. The
reference prior (and hence the original degree cutoff d) stays fixed. -/
noncomputable section
open scoped Classical ENNReal NNReal BigOperators Topology
open Set Filter MeasureTheory Finset
namespace Response.SATModel.ReverseReport

def subprobabilityCube (J : Type*) : Set (J→unitInterval) :=
  {q | ∀ s : Finset J, ∑ j∈s, (q j : ℝ)≤1}

theorem subprobabilityCube_closed (J : Type*) : IsClosed (subprobabilityCube J) := by
  have he : subprobabilityCube J = ⋂ s : Finset J, {q : J→unitInterval | ∑ j∈s,(q j : ℝ)≤1} := by
    ext q
    simp [subprobabilityCube]
  rw [he]
  apply isClosed_iInter
  intro s
  exact isClosed_le (continuous_finsetSum s fun j _=>continuous_subtypeVal.comp (continuous_apply j))
    continuous_const

abbrev CompactPosterior (J : Type*) := ↥(subprobabilityCube J)

instance compactPosterior_compact (J : Type*) : CompactSpace (CompactPosterior J) :=
  isCompact_iff_compactSpace.mp (subprobabilityCube_closed J).isCompact

def compactPosteriorCoeff {J : Type*} (j : J) : C(CompactPosterior J,ℝ≥0) :=
  ⟨fun q => ((q.val j : ℝ)).toNNReal,
    continuous_real_toNNReal.comp
      (continuous_subtypeVal.comp ((continuous_apply j).comp continuous_subtypeVal))⟩

theorem compactPosterior_total_le {J : Type*} (q : CompactPosterior J) :
    ∑' j : J,(compactPosteriorCoeff j q : ℝ≥0∞)≤1 := by
  rw [(_root_.tsum_eq_iSup_sum (α := ENNReal))]
  refine iSup_le ?_
  intro s
  change (∑ j∈s,ENNReal.ofReal (q.val j : ℝ))≤1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _=>(q.val j).2.1)]
  exact ENNReal.ofReal_le_ofReal (q.property s) |>.trans_eq ENNReal.ofReal_one

theorem compactPosterior_no_mass_loss {J : Type*} [Countable J]
    (γ : Measure (CompactPosterior J)) [IsProbabilityMeasure γ]
    (p : J→ℝ≥0∞) (hp : ∑' j,p j=1)
    (hCal : ∀ j,∫⁻ q,(compactPosteriorCoeff j q : ℝ≥0∞) ∂γ=p j) :
    ∀ᵐ q ∂γ,∑' j : J,(compactPosteriorCoeff j q : ℝ≥0∞)=1 := by
  have hm (j : J) : Measurable (fun q => (compactPosteriorCoeff j q : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable
  have hMean : ∫⁻ q,∑' j : J,(compactPosteriorCoeff j q : ℝ≥0∞) ∂γ=1 := by
    rw [lintegral_tsum (fun j=>(hm j).aemeasurable)]
    simpa only [hCal] using hp
  have hA : (fun q=>∑' j : J,(compactPosteriorCoeff j q : ℝ≥0∞)) ≤ᵐ[γ]
      (fun _=> (1:ℝ≥0∞)) := Eventually.of_forall compactPosterior_total_le
  exact ae_eq_of_ae_le_of_lintegral_le hA (by rw [hMean]; exact ENNReal.one_ne_top)
    measurable_const.aemeasurable (by rw [hMean]; simp)

theorem compactPosterior_weak_limit_no_mass_loss {J I : Type*} [Countable J]
    (F : Filter I) [NeBot F]
    (Γ : I→ProbabilityMeasure (CompactPosterior J)) (Γ₀ : ProbabilityMeasure (CompactPosterior J))
    (p : J→ℝ≥0∞) (hp : ∑' j,p j=1)
    (hΓ : Tendsto Γ F (𝓝 Γ₀))
    (hCal : ∀ j,Tendsto (fun k => ∫⁻ q,(compactPosteriorCoeff j q : ℝ≥0∞) ∂(Γ k : Measure _)) F (𝓝 (p j))) :
    ∀ᵐ q ∂(Γ₀ : Measure _),∑' j : J,(compactPosteriorCoeff j q : ℝ≥0∞)=1 := by
  apply compactPosterior_no_mass_loss _ p hp
  intro j
  exact tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_lintegral_continuousMap (compactPosteriorCoeff j)).continuousAt.tendsto.comp hΓ)
    (hCal j)

theorem compactPosteriorLaw_compact {J : Type*} [Countable J] :
    CompactSpace (ProbabilityMeasure (CompactPosterior J)) := inferInstance

#print axioms compactPosterior_no_mass_loss
#print axioms compactPosterior_weak_limit_no_mass_loss
#print axioms compactPosteriorLaw_compact
end Response.SATModel.ReverseReport


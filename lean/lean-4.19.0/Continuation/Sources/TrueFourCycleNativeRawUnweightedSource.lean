module

-- Unverified source: unweighted raw forcing on the actual time triangle.
public import TrueFourCycleNativeRawSourcePhysicalEnvelope
@[expose] public section

/-! For the physical-time (18) comparison use no log-time weighting.
The mixed error can be charged directly on the restricted square law;
no division by a small true or reference survival probability occurs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeSourceTimeTriangle : Set (ℝ×ℝ) := {z | z.2≤z.1}

theorem native_source_time_triangle_measurable : MeasurableSet nativeSourceTimeTriangle :=
  measurableSet_le measurable_snd measurable_fst

theorem eventually_native_raw_sources_unweighted (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (ρ : Offer→Equiv.Perm (Fin 3)),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        (∫ t,|nativeSourceOrderedEqualError n T (ρ T) t h| ∂clockMeasure))≤
          nativeConnectedTransferBudget W n
      ∧
      (∑ T∈physicalCompleteOffers n,∑ h∈Q.outcomes,Q.weight h*
        (∫ z in nativeSourceTimeTriangle,|nativeSourceMixedError n T (ρ T) z.1 z.2 h|
          ∂clockMeasure.prod clockMeasure))≤nativeConnectedTransferBudget W n := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let μ : Measure (ℝ×ℝ) := clockMeasure.prod clockMeasure
  let ν := μ.restrict nativeSourceTimeTriangle
  have h₁ : clockMeasure.real univ≤1 := by simp
  have h₂ : ν.real univ≤1 := by
    unfold ν Measure.real
    rw [Measure.restrict_apply_univ]
    calc
      (μ nativeSourceTimeTriangle).toReal ≤ (μ univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
      _ = 1 := by unfold μ; simp
  have hU₀ : ∀ᵐ t ∂clockMeasure,t∈Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hU₁ : ∀ᵐ z ∂ν,z.1∈Ioc (0:ℝ) 1 ∧ z.2∈Ioc (0:ℝ) 1 :=
    (native_source_unit_square_both : ∀ᵐ z ∂μ,z.1∈Ioc (0:ℝ) 1 ∧ z.2∈Ioc (0:ℝ) 1).filter_mono
      (ae_mono Measure.restrict_le_self)
  filter_upwards [eventually_native_connected_absolute_integrated_transfer W clockMeasure h₁,
    eventually_native_connected_absolute_integrated_transfer W ν h₂] with n hE hM
  intro ρ Q
  let roots (T : Offer) := nativeGateRootOrder T (ρ T)
  have hRoot (T : Offer) : Function.Injective (roots T) := native_gate_root_order_injective T (ρ T)
  constructor
  · apply hE roots hRoot (fun _ t _=>t) (fun _=>measurable_pi_lambda _ (fun _=>measurable_id))
    filter_upwards [hU₀] with t ht
    exact fun _ _=>ht.2
  · apply hM roots hRoot (fun _ z=>nativeGateCutoffs z.1 z.2)
    · intro T
      exact measurable_pi_lambda _ (fun j=>by
        fin_cases j
        · exact measurable_fst
        · exact measurable_snd
        · exact measurable_snd)
    · filter_upwards [hU₁] with z hz
      intro T j
      fin_cases j
      · exact hz.1.2
      · exact hz.2.2
      · exact hz.2.2

#print axioms eventually_native_raw_sources_unweighted
end
end JSP960.TrueFourCycle

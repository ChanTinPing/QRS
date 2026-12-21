module

public import SATEnergyActualRootedClause
public import Mathlib.Probability.ConditionalProbability
@[expose] public section

/-!
# Conditioning on true edge bits separates the two whole marked halves

A distinguished port of the actual clause gives one variable half
and an independent ordered pair forming its opposite half. First
require the sampled clause to be legal. Once both compatible edge
bits are fixed, that legality condition adds no further restriction.
The two conditional laws of the complete halves then factor.
-/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

theorem cond_product_rect {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set A} {T : Set B} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (cond μ S).prod (cond ν T) = cond (μ.prod ν) (S ×ˢ T) := by
  apply Measure.prod_eq
  intro a b ha hb
  rw [cond_apply (hS.prod hT),Set.prod_inter_prod,Measure.prod_prod,Measure.prod_prod,
    cond_apply hS,cond_apply hT,ENNReal.mul_inv]
  · ac_rfl
  · exact Or.inr (measure_ne_top _ _)
  · exact Or.inl (measure_ne_top _ _)

theorem cond_kept_then_rect {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set A} {T : Set B} {keep : Set (A × B)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hK : MeasurableSet keep) (hsub : S ×ˢ T ⊆ keep) :
    cond (cond (μ.prod ν) keep) (S ×ˢ T) = (cond μ S).prod (cond ν T) := by
  rw [cond_cond_eq_cond_inter hK (hS.prod hT),Set.inter_eq_right.mpr hsub,cond_product_rect μ ν hS hT]

def variableBitEvent (b : Bool) : Set MarkedPath := rootWarning ⁻¹' {b}

def clauseBitEvent (b : Bool) : Set (MarkedPath × MarkedPath) :=
  {r | (rootWarning r.1 && rootWarning r.2) = b}

theorem variableBitEvent_measurable (b : Bool) : MeasurableSet (variableBitEvent b) :=
  (measurableSet_singleton b).preimage rootWarning_measurable

theorem clauseBitEvent_measurable (b : Bool) : MeasurableSet (clauseBitEvent b) := by
  have hf : Measurable (fun v : MarkedPath × MarkedPath => (rootWarning v.1,rootWarning v.2)) :=
    (rootWarning_measurable.comp measurable_fst).prodMk (rootWarning_measurable.comp measurable_snd)
  exact ((measurable_of_finite (fun v : Bool × Bool => v.1 && v.2)).comp hf)
    (measurableSet_singleton b)

theorem edgeBitPair_subset_legal (i j : Bool) (h : ¬ (i = true ∧ j = true)) :
    variableBitEvent i ×ˢ clauseBitEvent j ⊆ allFalseMarksᶜ := by
  rintro p ⟨hi,hj⟩ hbad
  apply h
  rcases hbad with ⟨h₁,h₂,h₃⟩
  change rootWarning p.1 = i at hi
  change (rootWarning p.2.1 && rootWarning p.2.2) = j at hj
  change rootWarning p.1 = true at h₁
  change rootWarning p.2.1 = true at h₂
  change rootWarning p.2.2 = true at h₃
  exact ⟨hi.symm.trans h₁,by rw [h₂,h₃] at hj; exact hj.symm⟩

theorem clauseLegalMeasure_is_cond :
    ∀ᵐ p ∂clauseBareLaw,clauseLegalMeasure p = cond (rawClauseKernel p) allFalseMarksᶜ := by
  filter_upwards [clauseLegalMeasure_actual,rawClauseKernel_normalizer] with p hp hz
  ext S hS
  rw [hp S hS,cond_apply allFalseMarks_measurable.compl,hz.1,div_eq_mul_inv,Set.inter_comm S,mul_comm]

theorem rootedClause_given_edge_bits :
    ∀ᵐ p ∂clauseBareLaw,∀ i j : Bool,¬(i = true ∧ j = true) →
      cond (clauseLegalMeasure p) (variableBitEvent i ×ˢ clauseBitEvent j) =
        (cond (halfFullKernel p.1) (variableBitEvent i)).prod
          (cond ((halfFullKernel p.2.1).prod (halfFullKernel p.2.2)) (clauseBitEvent j)) := by
  filter_upwards [clauseLegalMeasure_is_cond] with p h
  intro i j hj
  rw [h,rawClauseKernel,Kernel.parallelComp_apply,Kernel.parallelComp_apply]
  exact cond_kept_then_rect _ _ (variableBitEvent_measurable i) (clauseBitEvent_measurable j)
    allFalseMarks_measurable.compl (edgeBitPair_subset_legal i j hj)

#print axioms rootedClause_given_edge_bits
end Response.SATModel.EnergyBridge
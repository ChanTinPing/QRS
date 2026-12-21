module

public import TrueFourCycleEffectiveProbeSignedExpansion
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem effective_event_weight_indicator {X : Type*} (S : Set X) :
    effectiveProbeEventWeight S=S.indicator (fun _=>1) := by
  classical
  funext x
  by_cases hx : x∈S <;> simp [effectiveProbeEventWeight,hx]

theorem effective_event_weight_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S) :
    Integrable (effectiveProbeEventWeight S) μ := by
  rw [effective_event_weight_indicator]
  exact (integrable_const _).indicator hS

theorem effective_event_weight_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} (hS : MeasurableSet S) :
    (∫ x,effectiveProbeEventWeight S x ∂μ)=(μ S).toReal := by
  rw [effective_event_weight_indicator,integral_indicator hS]
  simp [Measure.real]

theorem effective_event_weights_multiply {X : Type*} (S T : Set X) (x : X) :
    effectiveProbeEventWeight S x*effectiveProbeEventWeight T x=
      effectiveProbeEventWeight (S∩T) x := by
  classical
  by_cases hs : x∈S <;> by_cases ht : x∈T <;> simp [effectiveProbeEventWeight,hs,ht]

theorem effective_signed_event_sum_mean {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : I→Set X) (hS : ∀ i,MeasurableSet (S i)) (a : I→ℝ) :
    (∫ x, ∑ i,a i*effectiveProbeEventWeight (S i) x ∂μ)=
      ∑ i,a i*(μ (S i)).toReal := by
  rw [integral_finset_sum _ (fun i _=>(effective_event_weight_integrable μ (hS i)).const_mul _)]
  simp_rw [integral_const_mul,effective_event_weight_mean μ (hS _)]

/-- Exact finite covariance expansion for the signed endpoint sums.
This step acts only on the finite effective tape; it makes no comparison
between genuine and private exterior clock distributions. -/
theorem effective_signed_event_covariance {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : I→Set X) (T : J→Set X)
    (hS : ∀ i,MeasurableSet (S i)) (hT : ∀ j,MeasurableSet (T j)) (a : I→ℝ) (b : J→ℝ) :
    (∫ x,(∑ i,a i*effectiveProbeEventWeight (S i) x)*
          (∑ j,b j*effectiveProbeEventWeight (T j) x) ∂μ) -
      (∫ x,∑ i,a i*effectiveProbeEventWeight (S i) x ∂μ)*
      (∫ x,∑ j,b j*effectiveProbeEventWeight (T j) x ∂μ) =
    ∑ i,∑ j,(a i*b j)*((μ (S i∩T j)).toReal-(μ (S i)).toReal*(μ (T j)).toReal) := by
  have hPoint (x : X) : (∑ i,a i*effectiveProbeEventWeight (S i) x)*
      (∑ j,b j*effectiveProbeEventWeight (T j) x) =
      ∑ i,∑ j,(a i*b j)*effectiveProbeEventWeight (S i∩T j) x := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [←effective_event_weights_multiply]
    ring
  simp_rw [hPoint,effective_signed_event_sum_mean μ S hS,effective_signed_event_sum_mean μ T hT]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _
    (fun j _=>(effective_event_weight_integrable μ ((hS i).inter (hT j))).const_mul _))]
  simp_rw [effective_signed_event_sum_mean μ (fun j=>S _∩T j) (fun j=>(hS _).inter (hT j))]
  rw [sum_mul]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

#print axioms effective_signed_event_covariance
end
end JSP960.TrueFourCycle

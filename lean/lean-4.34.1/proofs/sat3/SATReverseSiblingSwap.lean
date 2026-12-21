module

public import SATReverseActualClauseTilt
@[expose] public section

/-! Changing sides in a sibling bill does not reveal a hidden choice:
pull both likelihoods and the original normalizer through the same
coordinate exchange, before evaluating relative entropy. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory InformationTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem pairCutRead_swap (n : ℕ) : pairCutRead n ∘ Prod.swap=pairCutRead n := by
  funext w
  exact mul_comm _ _

theorem pairCutRead_meas (n : ℕ) : Measurable (pairCutRead n) := by
  have h : Measurable (cutRead n) := measurable_subtypeVal.comp (windowField_meas n)
  exact (h.comp measurable_snd).mul (h.comp measurable_fst)

variable {A : Type*} [MeasurableSpace A]

theorem reverseRefreshBill_swap (n : ℕ) (ξ : Measure A) (x : A→InteriorField)
    (ν τ θ : Measure (FieldWindow n)) [SFinite ν] [SFinite τ] [SFinite θ]
    (b : Bool) :
    reverseRefreshBill ξ x (θ.prod ν) (θ.prod τ) (pairCutRead n) b =
    siblingRefreshBill ξ x θ (cutRead n) ν τ (cutRead n) b := by
  have hm := reverseBitMean_comp (Measure.measurePreserving_swap (μ:=θ) (ν:=ν))
    (pairCutRead_meas n) b
  have hf := reverseBitLikelihood_comp (Measure.measurePreserving_swap (μ:=θ) (ν:=ν))
    (pairCutRead_meas n) (pairCutRead_mem n) b
  have hg := reverseBitLikelihood_comp (Measure.measurePreserving_swap (μ:=θ) (ν:=τ))
    (pairCutRead_meas n) (pairCutRead_mem n) b
  rw [pairCutRead_swap] at hm hf hg
  unfold reverseRefreshBill
  rw [hm,hf,hg]
  rfl

#print axioms reverseRefreshBill_swap
end Response.SATModel.ReverseReport

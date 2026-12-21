module

public import SATReverseHistoryFibreKL
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
@[expose] public section

/-! Chain rule before evaluating a local report. The word is sampled
first and need not be recoverable from the report. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

variable {A B : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace B]

def fromCountable (K : A → Measure B) : Kernel A B :=
  ⟨K,measurable_of_countable _⟩

instance fromCountable_markov (K : A → Measure B) [∀ a,IsProbabilityMeasure (K a)] :
    IsMarkovKernel (fromCountable K) := ⟨fun a=>inferInstanceAs (IsProbabilityMeasure (K a))⟩

theorem mix_kl (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : A → Measure B) [∀ a,IsProbabilityMeasure (K a)] [∀ a,IsProbabilityMeasure (L a)] :
    klDiv (fromCountable K ∘ₘ P) (fromCountable L ∘ₘ Q) ≤
      klDiv P Q + ∫⁻ a,klDiv (K a) (L a) ∂P := by
  by_cases ht : (∫⁻ a,klDiv (K a) (L a) ∂P)=∞
  · simp [ht]
  have hAC : ∀ᵐ a ∂P, fromCountable K a ≪ fromCountable L a := by
    filter_upwards [ae_lt_top (μ:=P) (measurable_of_countable _) ht] with a ha
    exact (klDiv_ne_top_iff.mp ha.ne).1
  have h := klDiv_map_le (P ⊗ₘ fromCountable K) (Q ⊗ₘ fromCountable L) measurable_snd
  rw [klDiv_compProd_eq_add,sharedPrefix_kl _ _ _ hAC] at h
  rw [← Measure.snd_compProd,← Measure.snd_compProd]
  exact h

theorem fromCountable_apply (K : A → Measure B) (P : Measure A) :
    fromCountable K ∘ₘ P = Measure.sum fun a=>P {a} • K a := by
  ext1 s hs
  rw [Measure.bind_apply hs (fromCountable K).aemeasurable,Measure.sum_apply _ hs,lintegral_countable']
  simp only [_root_.smul_apply,smul_eq_mul]
  exact tsum_congr (fun i => mul_comm _ _)

#print axioms mix_kl
end Response.SATModel.ReverseReport

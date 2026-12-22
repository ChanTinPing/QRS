module

public import SATReverseMeasurableKLHistory
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
@[expose] public section

/-! An actual reverse scan may have continuous fields and countable
addresses. A common-prefix KL bill is the integral of its genuine
fibre KL bills. The prefix law here is always the original one. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter ProbabilityTheory InformationTheory Finset
namespace Response.SATModel.ReverseReport

theorem sharedPrefix_kl {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountableOrCountablyGenerated A B]
    (μ : Measure A) [IsFiniteMeasure μ] (κ η : Kernel A B)
    [IsMarkovKernel κ] [IsMarkovKernel η] (h : ∀ᵐ a ∂μ,κ a ≪ η a) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a,klDiv (κ a) (η a) ∂μ := by
  have hAC : μ ⊗ₘ κ ≪ μ ⊗ₘ η := Measure.absolutelyContinuous_compProd_right_iff.mpr h
  have hm : Measurable (fun p : A×B =>
      ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal))) :=
    (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hAC,
    lintegral_congr_ae ((rnDeriv_measure_compProd_right μ κ η).mono (fun p hp => by
      rw [hp])),Measure.lintegral_compProd hm]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  rw [klDiv_eq_lintegral_klFun_of_ac ha]
  apply lintegral_congr_ae
  exact (Kernel.rnDeriv_eq_rnDeriv_measure (κ:=κ) (η:=η) (a:=a)).mono (fun _ hb => congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (klFun z.toReal)) hb)

theorem markedTrace_kl_fibres {A : Type} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (K L : ∀ n,Kernel (LiveHistory A n) A)
    [∀ n,IsMarkovKernel (K n)] [∀ n,IsMarkovKernel (L n)]
    (n : ℕ) (h : ∀ j<n,∀ᵐ p ∂markedTrace K j,K j p ≪ L j p) :
    klDiv (markedTrace K n) (markedTrace L n)=
      ∑ j∈range n,∫⁻ p,klDiv (K j p) (L j p) ∂markedTrace K j := by
  rw [markedTrace_kl_sum]
  exact sum_congr rfl (fun j hj => sharedPrefix_kl _ _ _ (h _ (mem_range.mp hj)))

#print axioms sharedPrefix_kl
#print axioms markedTrace_kl_fibres
end Response.SATModel.ReverseReport


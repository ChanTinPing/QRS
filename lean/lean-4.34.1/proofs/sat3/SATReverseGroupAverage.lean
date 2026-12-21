module

public import SATReverseForgottenReportEvent
@[expose] public section

/-! At one fixed visible starting group, the hidden reverse truncation is
re-drawn from the original group's marginal, with the answer unchanged.
The new comparison law is indeed invariant: it is exactly independent of
that hidden truncation. This argument allows arbitrary measurable answers. -/
noncomputable section
open scoped ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

variable {U B : Type*} [MeasurableSpace U] [MeasurableSpace B]

def redrawReverse (m : Measure U) : Kernel (U×B) (U×B) :=
  Kernel.const U m ∥ₖ Kernel.id

instance redrawReverse_markov (m : Measure U) [IsProbabilityMeasure m] :
    IsMarkovKernel (redrawReverse (B:=B) m) := by
  unfold redrawReverse
  infer_instance

theorem redrawReverse_comp (m : Measure U) [IsProbabilityMeasure m] (P : Measure (U×B)) [IsProbabilityMeasure P] :
    redrawReverse m ∘ₘ P = m.prod P.snd := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.prod_apply_symm hs, Measure.snd,
    lintegral_map (measurable_measure_prodMk_right hs) measurable_snd]
  apply lintegral_congr
  intro a
  rw [redrawReverse, Kernel.parallelComp_apply, Kernel.const_apply, Kernel.id_apply,
    Measure.prod_apply_symm hs,lintegral_dirac' _ (measurable_measure_prodMk_right hs)]

theorem reverse_group_own_average_event_kl
    (P : Measure (U×B)) [IsProbabilityMeasure P] (q : Measure B) [IsProbabilityMeasure q]
    (h : klDiv P (P.fst.prod q) ≠ ∞) (s : Set (U×B)) :
    |P.real s - (P.fst.prod P.snd).real s|^2 ≤ 16*(klDiv P (P.fst.prod q)).toReal := by
  have hFixed : redrawReverse P.fst ∘ₘ P.fst.prod q = P.fst.prod q := by
    rw [redrawReverse_comp, Measure.snd_prod]
  simpa only [redrawReverse_comp] using
    forgotten_report_event_kl P (P.fst.prod q) (redrawReverse P.fst) hFixed h s

#print axioms redrawReverse_comp
#print axioms reverse_group_own_average_event_kl
end Response.SATModel.ReverseReport


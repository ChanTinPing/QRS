module

public import TrueFourCycleRestoreRawMissingBound
public import TrueFourCycleRestoreTwoMarkMax
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical ENNReal
noncomputable section

abbrev RestoreRanks (os : List Offer) := Fin (Fintype.card (OfferType os)) ≃ OfferType os

def restoreClockScore (os : List Offer) (F : List Offer→ℝ) (x : OfferType os→ℝ) : ℝ :=
  ∑ r : RestoreRanks os,(PriorityClockLaw.chamber r).indicator (fun _=>F (rankList r)) x

theorem restore_clock_score_on_chamber (os : List Offer) (F : List Offer→ℝ)
    (r : RestoreRanks os) (x : OfferType os→ℝ) (hr : x∈PriorityClockLaw.chamber r) :
    restoreClockScore os F x=F (rankList r) := by
  unfold restoreClockScore
  rw [Finset.sum_eq_single r]
  · exact Set.indicator_of_mem hr _
  · intro r' _ hne
    apply Set.indicator_of_notMem
    intro h
    exact hne (PriorityClockLaw.chamber_unique h hr)
  · simp

set_option maxHeartbeats 400000 in
theorem restore_clock_score_integral (os : List Offer) (F : List Offer→ℝ) :
    (∫ x,restoreClockScore os F x ∂(PriorityClockLaw.clockMeasure clockMeasure)) =
      mean (rankOutcomeLaw (Fintype.equivFin (OfferType os)).symm) (fun r=>F (rankList r)) := by
  classical
  let d := Fintype.card (OfferType os)
  let e : RestoreRanks os := (Fintype.equivFin (OfferType os)).symm
  let G (r : RestoreRanks os) := F (rankList r)
  let μ : Measure (OfferType os → ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let W (r : RestoreRanks os) := (PriorityClockLaw.chamber r).indicator (fun _ => G r)
  have hI (r : RestoreRanks os) : Integrable (W r) μ :=
    (integrable_const _).indicator (PriorityClockLaw.measurable_chamber r)
  have hOut : (rankOutcomeLaw e).outcomes = (Finset.univ : Finset (RestoreRanks os)) := by
    ext r
    simp [rankOutcomeLaw]
  have hMean : mean (rankOutcomeLaw e) G = ∑ r, (d.factorial:ℝ)⁻¹*G r := by
    unfold mean
    rw [hOut]
    rfl
  change (∫ x, ∑ r, W r x ∂μ) = mean (rankOutcomeLaw e) G
  rw [hMean, integral_finsetSum _ (fun r _ => hI r)]
  apply Finset.sum_congr rfl
  intro r _
  unfold W
  rw [integral_indicator (PriorityClockLaw.measurable_chamber r),integral_const,
    Measure.real,Measure.restrict_apply_univ]
  change (μ (PriorityClockLaw.chamber r)).toReal * G r = _
  rw [show μ (PriorityClockLaw.chamber r)=(d.factorial:ℝ≥0∞)⁻¹ from
    PriorityClockLaw.uniform_rank clockMeasure r,ENNReal.toReal_inv,ENNReal.toReal_natCast]

def restoreLiteralOrderScore {n : ℕ} (g : Graph) (q : ℝ) (a b c d : Fin n) (ls : List Offer) : ℝ :=
  (∏ i,(bit (decide (nativeRimEdges a b c d i∈(scan g ls).1))-q)) -
    (∏ i,(bit (decide (nativeRimEdges a b c d i∈
      (scan g (ls.filter fun T=> !nativeRimInternal a b c d T)).1))-q))

/-- Same signed restoration forecast on the literal product of all
    physical suffix clocks. ON and OFF see the original rank jointly. -/
theorem restore_raw_cell_eq_literal_clock_integral {n : ℕ} (all : Finset Offer)
    (g : Graph) (q : ℝ) (a b c d : Fin n) :
    nativeRimRestoreTerm all g q a b c d =
      ∫ x,restoreClockScore (suffixCatalog all g) (restoreLiteralOrderScore g q a b c d) x
        ∂(PriorityClockLaw.clockMeasure clockMeasure) := by
  rw [restore_clock_score_integral]
  rfl

end
end JSP960.TrueFourCycle

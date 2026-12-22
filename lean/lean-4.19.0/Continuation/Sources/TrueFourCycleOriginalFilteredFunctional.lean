module

public import TrueFourCycleOriginalFilteredMarginal
public import TrueFourCycleNativeTerminalRankTransfer
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 3000000 in
private theorem off_chamber_weighted_sum {I : Type*} [Fintype I] [DecidableEq I]
    (d : ℕ) (G : (Fin d≃I)→ℝ) :
    (∫ x,∑ r,(PriorityClockLaw.chamber r).indicator (fun _=>G r) x
      ∂(PriorityClockLaw.clockMeasure (I:=I) clockMeasure)) =
      ∑ r,(d.factorial:ℝ)⁻¹*G r := by
  classical
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let μ : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let W (r : Fin d≃I) := (PriorityClockLaw.chamber r).indicator (fun _=>G r)
  have hI (r : Fin d≃I) : Integrable (W r) μ :=
    (integrable_const _).indicator (PriorityClockLaw.measurable_chamber r)
  change (∫ x, ∑ r,W r x ∂μ) = _
  rw [integral_finsetSum _ (fun r _ => hI r)]
  apply Finset.sum_congr rfl
  intro r _
  unfold W
  rw [integral_indicator (PriorityClockLaw.measurable_chamber r),integral_const,
    Measure.real,Measure.restrict_apply_univ]
  change (μ (PriorityClockLaw.chamber r)).toReal * G r = _
  rw [show μ (PriorityClockLaw.chamber r)=(d.factorial:ℝ≥0∞)⁻¹ from
    PriorityClockLaw.uniform_rank clockMeasure r,ENNReal.toReal_inv,ENNReal.toReal_natCast]

private theorem off_rank_factorial_mean {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (e : Fin d≃I) (G : (Fin d≃I)→ℝ) :
    mean (rankOutcomeLaw e) G=∑ r,(d.factorial:ℝ)⁻¹*G r := by
  classical
  have hOut : (rankOutcomeLaw e).outcomes=(Finset.univ : Finset (Fin d≃I)) := by
    ext r
    simp [rankOutcomeLaw]
  unfold mean
  rw [hOut]
  apply Finset.sum_congr rfl
  intro r _
  rfl

set_option maxHeartbeats 1200000 in
/-- Several edges may be read in one score. No multiplication of
independent single-root means occurs in this transfer. -/
theorem masked_functional_original_suffix_rank
    (T : Finset Offer) (g : Graph) (keep : Offer → Bool) (F : Graph → ℝ) :
    let os := suffixCatalog T g
    let K := (os.filter keep).toFinset
    let inc : K ↪ OfferType os :=
      ⟨fun u=>⟨u.val,List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_toFinset.mp u.property)).1⟩,
        fun _ _ h=>Subtype.ext (congrArg (fun y : OfferType os => y.val) h)⟩
    (∫ x, F (scan g (openedOrder K.toList (rosterClock K (x ∘ inc)) 1)).1
      ∂(offerClock os)) =
    mean (suffixLaw T g) (fun r => F (scan g ((rankList r).filter keep)).1) := by
  classical
  intro os K inc
  let I := OfferType os
  let d := Fintype.card I
  let μ := offerClock os
  let G (r : Fin d ≃ I) := F (scan g ((rankList r).filter keep)).1
  let W (r : Fin d ≃ I) := (PriorityClockLaw.chamber r).indicator (fun _ => G r)
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hAE : (fun x => F (scan g (openedOrder K.toList (rosterClock K (x ∘ inc)) 1)).1)
      =ᵐ[μ] fun x => ∑ r, W r x := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=I) clockMeasure,
      iid_clock_coordinates_unit (I:=I)] with x hx hU
    obtain ⟨r,hr⟩ := PriorityClockLaw.exists_chamber hx
    have hOrder : openedOrder K.toList (rosterClock K (x ∘ inc)) 1 =
        (rankList r).filter keep :=
      retained_opened_order_eq_filtered_rank (suffixCatalog_nodup T g) keep x r hr
        (fun u => (hU u).2)
    rw [hOrder]
    symm
    rw [Finset.sum_eq_single r]
    · exact Set.indicator_of_mem hr _
    · intro e _ he
      exact Set.indicator_of_notMem (fun he' => he (PriorityClockLaw.chamber_unique he' hr)) _
    · intro h
      exact (h (Finset.mem_univ _)).elim
  change (∫ x, F (scan g (openedOrder K.toList (rosterClock K (x ∘ inc)) 1)).1 ∂μ) =
    mean (suffixLaw T g) G
  rw [integral_congr_ae hAE]
  have hMean : (∫ x,∑ r,W r x ∂μ)=∑ r,(d.factorial:ℝ)⁻¹*G r :=
    off_chamber_weighted_sum d G
  exact hMean.trans ((off_rank_factorial_mean (Fintype.equivFin I).symm G).symm)

#print axioms masked_functional_original_suffix_rank
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleRestoreRankClock
public import TrueFourCycleRestoreNamedTape
public import BookJointSurvivalOrderLaw
public import BookPrivateCavityStrictTape
public import BookPrivateCavityUnitSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.RankPermutation JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open scoped Classical
noncomputable section

theorem restore_full_iid_ranks_strictly_inside (os : List Offer) :
    ∀ᵐ x : OfferType os→ℝ ∂(PriorityClockLaw.clockMeasure clockMeasure),
      ∃ r : RestoreRanks os, x∈PriorityClockLaw.chamber r ∧
        ∀ U∈rankList r,physicalTapeExtend os x U∈Ioo (0:ℝ) 1 := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hOne : ∀ᵐ x : OfferType os→ℝ ∂(PriorityClockLaw.clockMeasure clockMeasure),
      ∀ T : OfferType os,x T≠1 := by
    apply Filter.eventually_all.mpr
    intro T
    exact (Measure.tendsto_eval_ae_ae (i:=T) (μ:=fun _ : OfferType os=>clockMeasure)).eventually
      (ae_clock_ne 1)
  filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure,
    iid_clock_coordinates_unit (I:=OfferType os),hOne] with x hx hU hO
  obtain ⟨r,hr⟩ := PriorityClockLaw.exists_chamber hx
  refine ⟨r,hr,?_⟩
  intro U hU'
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU'
  rw [physicalTapeExtend_apply]
  exact ⟨(hU (r i)).1,lt_of_le_of_ne (hU (r i)).2 (hO (r i))⟩

theorem restore_filtered_rank_same_exterior_bank (os : List Offer)
    (off : Offer→Bool) (x : OfferType os→ℝ) (r : RestoreRanks os) (hN : os.Nodup) :
    let ys := fun T=>x (restoreExternalOfferEmb off T)
    (restoreExterior off (rankList r)).Perm (restoreExterior off os) ∧
      ∀ T : OfferType (restoreExterior off os),
        physicalTapeExtend os x T.val=ys T := by
  intro ys
  refine ⟨(rankList_perm_roster hN r).filter _,?_⟩
  intro T
  exact physicalTapeExtend_apply os x (restoreExternalOfferEmb off T)

/-- Exact raw restoration integrand on one atomless physical product.
    The ON order and its filtered OFF order are not independent. -/
theorem restore_raw_clock_ae_realization {n : ℕ} (all : Finset Offer)
    (g : Graph) (b : ℝ) (a c d e : Fin n) :
    let os := suffixCatalog all g
    ∀ᵐ x : OfferType os→ℝ ∂(PriorityClockLaw.clockMeasure clockMeasure),
      ∃ r : RestoreRanks os, (rankList r).Perm os ∧
        (rankList r).Pairwise (fun T U=>physicalTapeExtend os x T<physicalTapeExtend os x U) ∧
        (∀ T∈rankList r,physicalTapeExtend os x T∈Ioo (0:ℝ) 1) ∧
        restoreClockScore os (restoreLiteralOrderScore g b a c d e) x =
          restoreLiteralOrderScore g b a c d e (rankList r) := by
  intro os
  filter_upwards [restore_full_iid_ranks_strictly_inside os] with x hx
  obtain ⟨r,hr,hI⟩ := hx
  exact ⟨r,rankList_perm_roster (suffixCatalog_nodup all g) r,
    rankList_strictly_ordered hr,hI,restore_clock_score_on_chamber os _ r x hr⟩

end
end JSP960.TrueFourCycle

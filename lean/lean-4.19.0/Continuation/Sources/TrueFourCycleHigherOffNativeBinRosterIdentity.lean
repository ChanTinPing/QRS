module

public import TrueFourCycleHigherOffNativePaidFibreSum
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

/-- Equality of lists (not only of their supports), so both paid event fibres
carry exactly the same actual typed addresses and physical root calls. -/
theorem higher_off_same_native_bin_roster {n : ℕ} (T : Finset Offer) (G : Graph)
    (v : HigherOffTuple n) :
    higherOffNativeRoster T G (higherOffSeen v) =
      (suffixCatalog T G).filter (fun U=> !nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 U) := by
  unfold higherOffNativeRoster trimOffers
  apply List.filter_congr
  intro U hU
  have hT : U∈T := by
    have hM : U∈(suffixCatalog T G).toFinset := List.mem_toFinset.mpr hU
    rw [show (suffixCatalog T G).toFinset=liveProposals T G by simp [suffixCatalog]] at hM
    exact (Finset.mem_filter.mp hM).1
  apply Bool.eq_iff_iff.mpr
  simp only [nativeRimInternal, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  exact not_congr ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨hT, h⟩⟩

theorem higher_off_native_bin_passive {n : ℕ} (T : Finset Offer) (G : Graph)
    (v : HigherOffTuple n) (seed : Finset Edge) (hSeed : seed=within (higherOffSeen v) G.toFinset)
    (S : Finset (Fin 4)) (q B : ℝ) (hq : 0≤q ∧ q≤1)
    (hDebt : |suffixCenteredMoment (suffixLaw T G)
      (nativeRimOffReadout T G v.1 v.2.1 v.2.2.1 v.2.2.2) S|≤B) :
    |suffixPartitionContribution (suffixLaw T G)
      (nativeRimOffReadout T G v.1 v.2.1 v.2.2.1 v.2.2.2) q S|
      ≤ B*q^((Sᶜ\higherOffCellLive v seed).card) := by
  apply higher_off_same_q_sector_mul_debt _ _ _ _ _ _ hq _
    (higher_off_masked_rim_absent_from_induced_cell T G v seed hSeed) hDebt
  intro i
  unfold suffixMarginal
  constructor
  · unfold mean
    apply Finset.sum_nonneg
    intro w hw
    unfold nativeRimOffReadout
    exact mul_nonneg ((suffixLaw T G).weight_nonneg w hw) (by dsimp only; unfold bit; split <;> norm_num)
  · calc
      _ ≤ mean (suffixLaw T G) (fun _ => (1:ℝ)) := by
        unfold mean
        apply Finset.sum_le_sum
        intro w hw
        apply mul_le_mul_of_nonneg_left _ ((suffixLaw T G).weight_nonneg w hw)
        unfold nativeRimOffReadout
        dsimp only
        unfold bit
        split <;> norm_num
      _ = 1 := by simp [mean,(suffixLaw T G).total]

#print axioms higher_off_same_native_bin_roster
#print axioms higher_off_native_bin_passive
end
end JSP960.TrueFourCycle

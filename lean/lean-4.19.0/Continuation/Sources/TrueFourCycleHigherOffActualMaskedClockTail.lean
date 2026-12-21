module

public import TrueFourCycleHigherOffNativeCellInputs
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline Filter MeasureTheory
open scoped Classical Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_native_roster_subset (T : Finset Offer) (G : Graph) (seen : Finset ℕ) :
    (higherOffNativeRoster T G seen).toFinset⊆(suffixCatalog T G).toFinset := by
  intro U hU
  exact List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hU)).1

theorem eventually_higher_off_actual_masked_clock_tail (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    let H := lowerCommonSteps n
    ∀ h : PrefixTrace H, traceGood (nativeC4Strong n) 0 g h →
      ∀ seen : Finset ℕ, seen.card≤4 →
      ∀ W : ℕ, 0<W → W≤5 →
      let os := higherOffNativeRoster T (host g h) seen
      ((PriorityClockLaw.clockMeasure JSP960.BookPrivateCavity.clockMeasure)
        {x | ¬higherOffTerminalClockGate (os:=os) (W:=W) (nativeTerminalDepth n) x}).toReal
          ≤(n:ℝ)^(-A) := by
  filter_upwards [eventually_higher_off_original_good_prefix 0 (by norm_num) 94,
    eventually_higher_off_masked_raw_n_pow A,eventually_ge_atTop (1:ℕ)] with n hG hRaw hn
  intro T g H h hKeep seen hSeen W hW hW' os
  obtain ⟨hEnd,_,_⟩ := hG.2.2 h hKeep seen hSeen
  have hSub := higher_off_native_roster_subset T (host g h) seen
  have hToT : (suffixCatalog T (host g h)).toFinset⊆T := by
    simp [suffixCatalog,liveProposals,Finset.filter_subset]
  have hCard : os.toFinset.card≤n^3 :=
    (Finset.card_le_card (hSub.trans hToT)).trans (completeTriangleRoster_card n)
  have hRows (e : Edge) : (incidence os.toFinset e).card≤sharedUpperRows n := by
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans
      (hEnd.rows native_c4_cut_a_pos.le hn e)
  exact hRaw os W hW hW' hCard hRows

#print axioms eventually_higher_off_actual_masked_clock_tail
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankPrivateTerminalL1
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

/-- The raw-history guard is a real accepted-prefix event on the same
rank used by the local and global source gates. No independence is used. -/
theorem eventually_effective_proxy_raw_history_rank_tail :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ=>decide ((n:ℝ)^(7/8:ℝ) < nativeRawProxyErrorAmount n (t4ActualPrefixTrace n ξ))) ≤
        2946*(n:ℝ)^(-(1/8):ℝ) := by
  classical
  filter_upwards [eventually_native_raw_proxy_rank_reference_endpoint] with n hRaw
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let g := physicalCompleteGraph n
  let f (h : PrefixTrace H) := decide ((n:ℝ)^(7/8:ℝ) < nativeRawProxyErrorAmount n h)
  exact (rank_accepted_prefix_probability T H g (completeInitial_nodup n) f).trans_le hRaw.1

#print axioms eventually_effective_proxy_raw_history_rank_tail
end
end JSP960.TrueFourCycle

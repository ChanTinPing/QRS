module

-- Source only. The occupied half and exact split are separately strict (4231/4231).
public import TrueFourCycleAdjacentOpenNativeLocalRank
public import TrueFourCycleAdjacentOffCanonicalSplit
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical Topology
noncomputable section

/-- The true original conditional adjacent OFF on the accepted common cut.
No entire-edge proxy/private L1 and no supplied open-sector limit. -/
theorem native_adjacent_true_local_box_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε≤|prefixAdjacentTrueNormalized n (host (physicalCompleteGraph n) w)|)))
      atTop (𝓝 0) :=
  native_adjacent_true_tail_of_open native_adjacent_open_local_box_normalized_tail ε hε

#print axioms native_adjacent_true_local_box_tail
end
end JSP960.TrueFourCycle

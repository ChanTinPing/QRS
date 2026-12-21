module

public import RemovalTerminalLawEarlyTrackingBFLRoleClosePhysical
public import BookPrivateCavityBFLFinalMaximum
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open BookPrivateCavity BookJointSurvival.Timeline CodegreeMomentAssembly
open BookSingleSurvival Filter
open scoped Topology

theorem eventually_bflRole_canonical_physical_drift :
    ∀ᶠ n : ℕ in atTop,canonicalBFLPhysicalDrift n := by
  apply eventually_bflRole_closed_physical_drift canonicalBFLM
  all_goals norm_num [canonicalBFLM,canonicalBFLGamma,canonicalBFLError]

/-- For the actual uniformly random triangle-removal terminal graph,
the maximum number of common neighbors divided by log n/log log n
converges in probability to 2. No tracking/drift assumptions remain. -/
theorem physical_normalized_maximum_codegree :
    ∀ ε > (0:ℝ), Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (ε ≤ |(maximumCodegree (Finset.range n) (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r):ℝ)/codegreeScale n-2|))) atTop (𝓝 0) :=
  physical_normalized_max_codegree_of_canonical_drift eventually_bflRole_canonical_physical_drift

end JSP960.RemovalTerminalLaw

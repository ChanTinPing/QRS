module

public import BookJointSurvivalNormalizedMax
public import BookPrivateCavityBFLStripeTransfer
@[expose] public section

/-! Complete reduction to the single stopped BFL strip failure. This
entry point uses the shared exact accepted cutoff and physical
trajectory in every input and every terminal probability. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly Filter
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def physicalBFLFailureAtSharedCut (M : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  trackingHit (physicalCompleteOffers n) ∅ (fun z => lowerCommonSteps n ≤ z.index)
    (fun z => ¬sharedBFLStripe n M γ z) (lowerCommonSteps n) (physicalCompleteTrackingState n)

theorem physical_normalized_max_codegree_from_shared_BFL (M : ℕ) {γ : ℝ}
    (hM : 3 ≤ M) (hMcut : 1/(M:ℝ) ≤ 1/10000000000) (hγ : 0 < γ)
    (hFail : Tendsto (physicalBFLFailureAtSharedCut M γ) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (ε ≤ |(maximumCodegree (Finset.range n) (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r):ℝ)/codegreeScale n-2|))) atTop (𝓝 0) := by
  let a := min (γ/2) sharedCutEta
  have ha : 0 < a := lt_min (by linarith) sharedCutEta_lower_admissible.1
  have haThin : a ≤ 2*sharedCutEta :=
    (min_le_right ..).trans (by linarith [sharedCutEta_lower_admissible.1])
  have haγ : a < γ := (min_le_left ..).trans_lt (by linarith)
  exact physical_normalized_max_codegree_tendsto_two_from_live_rows ha haThin
    (actual_live_rows_tendsto_from_sharedBFL haγ M hM hMcut hFail)

end
end JSP960.BookJointSurvival.Timeline

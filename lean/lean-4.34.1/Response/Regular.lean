import Response.Regular.ChannelSharp
import Response.Regular.SlotEstimates
import Response.Regular.SlotLimit
import Response.Regular.MeshEndpoint
import Response.Regular.SplitAction
import Response.Regular.LowFull
import Response.Regular.MeshModel
import Response.Regular.PivotGaussian
import Response.Regular.PivotLeading
import Response.Regular.PivotTypes
import Response.Regular.PivotIntegral
import Response.Regular.Subexponential
import Response.Regular.LowAverage
import Response.Regular.TwinMoments
import Response.Regular.ForestLower
import Response.Regular.ColouredLoss
import Response.Regular.ResidualCycleLoss
import Response.Regular.ResidualBlockLoss
import Response.Regular.IsolationLoss
import Response.Regular.TwinSecond
import Response.Regular.Twin
import Response.Regular.ProfileExpansion
import Response.Regular.TypePayment
import Response.Regular.ReversalLower
import Response.Regular.ExpansionLoss
import Response.Regular.ExpansionBound
import Response.Regular.PrescribedTape
import Response.Regular.LargeChanges
import Response.Regular.SupportTail
import Response.Regular.PrunedSecond
import Response.Regular.WarningMiddle
import Response.Regular.IntermediateTransfer
import Response.Regular.OrdinaryPairBound
import Response.Regular.LowOverlap
import Response.Regular.UniformWildRows
import Response.Regular.UniformWildLog
import Response.Regular.ExceptionalCriterion
import Response.Regular.UniformHardLarge
import Response.Regular.UniformHardLog
import Response.Regular.UniformHardRows
import Response.Regular.UniformRegularRows
import Response.Regular.RegularEnergy
import Response.Regular.RegularSum
import Response.Regular.PricedGradients
import Response.Regular.SetTail
import Response.Regular.SmallAvoid
import Response.Regular.UniformSelected
import Response.Regular.ChargedBlock
import Response.Regular.UniformStar
import Response.Regular.PinRemainder
import Response.Regular.RemainderCriterion
import Response.Regular.SoftLines
import Response.Regular.SplitTransfer
import Response.Regular.PointwiseCriterion
import Response.Regular.UniformCancellation
import Response.Regular.CoupledDivergence
import Response.Regular.Changes
import Response.Regular.ModelInputs
import Response.Regular.Quantitative
import Response.Regular.Expansion
import Response.Regular.Window
import Response.Regular.Speed
import Response.Regular.ConditionalReplace
import Response.Regular.Bracket
import Response.Regular.HardMoments
import Response.Regular.Singleton
import Response.Regular.LowUnique
import Response.Regular.EdgeEntropy
import Response.Regular.Preimage
import Response.Regular.FiniteDirectional
import Response.Regular.ProductBase
import Response.Regular.Perturbation
import Response.Regular.Operator
import Response.Regular.FromCycles
import Response.Regular.Uniform
import Response.Regular.CycleScale
import Response.Regular.Transfer
import Response.Regular.Lattice
import Response.Regular.Positive
import Response.Regular.Factorial
import Response.Regular.WarningRatio
import Response.Regular.PinTail
import Response.Regular.Reversal
import Response.Regular.Excess
import Response.Regular.Distribution
import Response.Regular.Locator
import Response.Regular.Occupancy
import Response.Regular.Support

open Filter
open scoped Classical
noncomputable section
namespace Response.Regular

def answer (positive : ℕ → Prop) (d : ℕ) :=
  if d = locator (chosen d) ∧ ¬positive (chosen d) then chosen d + 1 else chosen d

/-- Logical passage from the two k-colourability limits (4) to one-point
concentration (5). The hypotheses are the probabilistic input of this step. -/
theorem onePoint_of_sides {K d : ℕ} (hK : 3 ≤ K) (hd : locator K < d)
    (positive : ℕ → Prop)
    (yes : ∀ k ≥ K, d < locator k ∨ (d = locator k ∧ positive k) →
      Tendsto (cdf d k) (admissible d) (nhds 1))
    (no : ∀ k ≥ K, locator k < d ∨ (d = locator k ∧ ¬positive k) →
      Tendsto (cdf d k) (admissible d) (nhds 0)) :
    Tendsto (mass d (answer positive d)) (admissible d) (nhds 1) := by
  have hj := chosen_large hd
  obtain ⟨h3,hle⟩ := chosen_spec d
  unfold answer
  split
  · rename_i edge
    exact adjacent (no _ hj.le (.inr edge))
      (yes _ (by omega) (.inl (hle.trans_lt (locator_step h3))))
  · rename_i safe
    have high := yes (chosen d) hj.le (by
      rcases hle.lt_or_eq with lt | eq
      · exact .inl lt
      exact .inr ⟨eq,by by_contra hp; exact safe ⟨eq,hp⟩⟩)
    have low := no (chosen d - 1) (by omega) (.inl (below (by omega) (by omega)))
    have add : chosen d - 1 + 1 = chosen d := by omega
    have high' : Tendsto (cdf d (chosen d - 1 + 1)) (admissible d) (nhds 1) := by
      rw [add]; exact high
    simpa only [add] using adjacent low high'

/-- The rule with the actual arithmetic locator and fixed-point sign.
The remaining external comparison and model-specific moment hypotheses
are listed separately in ModelInputs. -/
theorem onePoint_of_estimates (outer : OuterEstimates) (inner : InnerEstimates) :
    ∀ᶠ d : ℕ in atTop,
      Tendsto (mass d (answer positiveAt d)) (admissible d) (nhds 1) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (sides_from_estimates outer inner)
  let K := max 3 k
  filter_upwards [eventually_gt_atTop (locator K),eventually_ge_atTop 3] with d h hd
  exact onePoint_of_sides (le_max_left 3 k) h positiveAt
    (fun j hj => (hk j ((le_max_right 3 k).trans hj) d hd).1)
    (fun j hj => (hk j ((le_max_right 3 k).trans hj) d hd).2)

end Response.Regular

module

public import Response.Regular.ChannelSharp
public import Response.Regular.SlotEstimates
public import Response.Regular.SlotLimit
public import Response.Regular.MeshEndpoint
public import Response.Regular.SplitAction
public import Response.Regular.LowFull
public import Response.Regular.MeshModel
public import Response.Regular.PivotGaussian
public import Response.Regular.PivotLeading
public import Response.Regular.PivotTypes
public import Response.Regular.PivotIntegral
public import Response.Regular.Subexponential
public import Response.Regular.LowAverage
public import Response.Regular.TwinMoments
public import Response.Regular.ForestLower
public import Response.Regular.ColouredLoss
public import Response.Regular.ResidualCycleLoss
public import Response.Regular.ResidualBlockLoss
public import Response.Regular.IsolationLoss
public import Response.Regular.TwinSecond
public import Response.Regular.Twin
public import Response.Regular.ProfileExpansion
public import Response.Regular.TypePayment
public import Response.Regular.ReversalLower
public import Response.Regular.ExpansionLoss
public import Response.Regular.ExpansionBound
public import Response.Regular.PrescribedTape
public import Response.Regular.LargeChanges
public import Response.Regular.SupportTail
public import Response.Regular.PrunedSecond
public import Response.Regular.WarningMiddle
public import Response.Regular.IntermediateTransfer
public import Response.Regular.OrdinaryPairBound
public import Response.Regular.LowOverlap
public import Response.Regular.UniformWildRows
public import Response.Regular.UniformWildLog
public import Response.Regular.ExceptionalCriterion
public import Response.Regular.UniformHardLarge
public import Response.Regular.UniformHardLog
public import Response.Regular.UniformHardRows
public import Response.Regular.UniformRegularRows
public import Response.Regular.RegularEnergy
public import Response.Regular.RegularSum
public import Response.Regular.PricedGradients
public import Response.Regular.SetTail
public import Response.Regular.SmallAvoid
public import Response.Regular.UniformSelected
public import Response.Regular.ChargedBlock
public import Response.Regular.UniformStar
public import Response.Regular.PinRemainder
public import Response.Regular.RemainderCriterion
public import Response.Regular.SoftLines
public import Response.Regular.SplitTransfer
public import Response.Regular.PointwiseCriterion
public import Response.Regular.UniformCancellation
public import Response.Regular.CoupledDivergence
public import Response.Regular.Changes
public import Response.Regular.ModelInputs
public import Response.Regular.Quantitative
public import Response.Regular.Expansion
public import Response.Regular.Window
public import Response.Regular.Speed
public import Response.Regular.ConditionalReplace
public import Response.Regular.Bracket
public import Response.Regular.HardMoments
public import Response.Regular.Singleton
public import Response.Regular.LowUnique
public import Response.Regular.EdgeEntropy
public import Response.Regular.Preimage
public import Response.Regular.FiniteDirectional
public import Response.Regular.ProductBase
public import Response.Regular.Perturbation
public import Response.Regular.Operator
public import Response.Regular.FromCycles
public import Response.Regular.Uniform
public import Response.Regular.CycleScale
public import Response.Regular.Transfer
public import Response.Regular.Lattice
public import Response.Regular.Positive
public import Response.Regular.Factorial
public import Response.Regular.WarningRatio
public import Response.Regular.PinTail
public import Response.Regular.Reversal
public import Response.Regular.Excess
public import Response.Regular.Distribution
public import Response.Regular.Locator
public import Response.Regular.Occupancy
public import Response.Regular.Support
@[expose] public section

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

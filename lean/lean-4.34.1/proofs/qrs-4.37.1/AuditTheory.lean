import Response.QRS
import Response.QRS.Coarse
import Response.QRS.CriticalScale
import Response.QRS.EvenStencil
import Response.QRS.Examples
import Response.QRS.Excess
import Response.QRS.Foundation
import Response.QRS.FourCorners
import Response.QRS.FourCornersCore
import Response.QRS.FourCornersPrime
import Response.QRS.FourCornersRetract
import Response.QRS.FourCornersWords
import Response.QRS.FourDraw
import Response.QRS.FourDrawAbsorption
import Response.QRS.FourDrawTable
import Response.QRS.Gram.Anchor
import Response.QRS.Gram.Binary
import Response.QRS.Gram.BinaryCall
import Response.QRS.Gram.CalibratedConverse
import Response.QRS.Gram.Chain
import Response.QRS.Gram.Chart
import Response.QRS.Gram.Core
import Response.QRS.Gram.Exchange
import Response.QRS.Gram.Experiments
import Response.QRS.Gram.Growth
import Response.QRS.Gram.Insertion
import Response.QRS.Gram.Limits
import Response.QRS.Gram.Observable
import Response.QRS.Gram.Probe
import Response.QRS.Gram.Projection
import Response.QRS.Gram.RawConverse
import Response.QRS.Gram.Reachable
import Response.QRS.Gram.Reverse
import Response.QRS.Gram.Scale
import Response.QRS.Gram.Selected
import Response.QRS.Gram.Stencil
import Response.QRS.LazyReflection
import Response.QRS.MinimumWordTable
import Response.QRS.MomentBase
import Response.QRS.MomentCheb
import Response.QRS.MomentClosure
import Response.QRS.MomentFinite
import Response.QRS.MomentFoundation
import Response.QRS.MomentQuotient
import Response.QRS.MomentStencil
import Response.QRS.MomentStencilLaw
import Response.QRS.MomentTwoCopy
import Response.QRS.MomentWitness
import Response.QRS.NestedBudget
import Response.QRS.PairLoss
import Response.QRS.PoissonReflection
import Response.QRS.Post
import Response.QRS.Records
import Response.QRS.Reflection
import Response.QRS.RetentionOrder
import Response.QRS.SeparatedCriterion
import Response.QRS.SeparatedEquivalence
import Response.QRS.SeparatedFreeze
import Response.QRS.SeparatedGates
import Response.QRS.SeparatedPath
import Response.QRS.SeparatedRows
import Response.QRS.SeparatedTests
import Response.QRS.SeparatedWitness
import Response.QRS.Transfer
import Response.QRS.Transfer.BinomialProxy
import Response.QRS.Transfer.DyadicReport
import Response.QRS.Transfer.PaidPath
import Response.QRS.Transfer.PaidTree
import Response.QRS.Transfer.Replica
import Response.QRS.Transfer.RootError
import Response.QRS.Transfer.SparseReport
import Response.QRS.TreeRemainder
import Response.QRS.TreeStep
import Response.QRS.Variance
import Lean.Util.CollectAxioms

#check Response.QRS.merge_iff_unique_table
#print axioms Response.QRS.unitMomentMatch_pattern
#print axioms Response.QRS.Examples.diagonal
#print axioms Response.QRS.Examples.marginals
#print axioms Response.QRS.Examples.selection
#print axioms Response.QRS.excess_iff
#print axioms Response.QRS.excess_push
#print axioms Response.QRS.variance
#print axioms Response.QRS.strict_gain
#print axioms Response.QRS.realizeColumn_total
#print axioms Response.QRS.realize_weighted
#print axioms Response.QRS.route_sum
#print axioms Response.QRS.MergeLaw.joint_transport
#print axioms Response.QRS.MomentWT.frozen_columns
#print axioms Response.QRS.MomentWT.exists_finite_separation
#print axioms Response.QRS.MomentWT.closesAt_iff
#print axioms Response.QRS.MomentWT.twoCopy_tv_le
#print axioms Response.QRS.Transfer.copy_error
#print axioms Response.QRS.Gram.positive_chart
#print axioms Response.QRS.Gram.Positive.reverse
#print axioms Response.QRS.Gram.Positive.nonexpansive
#print axioms Response.QRS.Gram.powers_project
#print axioms Response.QRS.Gram.log_project
#print axioms Response.QRS.Gram.selected_project
#print axioms Response.QRS.Gram.anchor_iff
#print axioms Response.QRS.Gram.Binary.test_iff
#print axioms Response.QRS.Gram.Binary.Test.raw
#print axioms Response.QRS.Gram.Binary.Test.selected
#print axioms Response.QRS.Gram.Binary.exchange_valid
#print axioms Response.QRS.Gram.Binary.raw_failure
#print axioms Response.QRS.Gram.Binary.calibrated
#print axioms Response.QRS.Gram.Binary.no_reweight
#print axioms Response.QRS.Gram.Binary.selected_failure
#print axioms Response.QRS.Gram.Step.comp
#print axioms Response.QRS.Gram.Step.guard_input
#print axioms Response.QRS.Gram.Step.raw
#print axioms Response.QRS.Gram.Step.selected
#print axioms Response.QRS.Gram.Step.update_comp
#print axioms Response.QRS.Gram.Step.weights_comp
#print axioms Response.QRS.Gram.Scale.order_iff
#print axioms Response.QRS.Gram.Scale.real_iff
#print axioms Response.QRS.Gram.Scale.positive_iff
#print axioms Response.QRS.Gram.Scale.step_iff
#print axioms Response.QRS.Gram.Probe.Bounded.step
#print axioms Response.QRS.Gram.Probe.dichotomy
#print axioms Response.QRS.Gram.Probe.terminal
#print axioms Response.QRS.Gram.Probe.extract
#print axioms Response.QRS.Gram.Probe.raw_iff_step
#print axioms Response.QRS.Gram.Probe.LocalRaw.contracts
#print axioms Response.QRS.Gram.Probe.trials_iff_step
#print axioms Response.QRS.Gram.Probe.raw_iff_trials
#print axioms Response.QRS.Gram.Probe.Trials.raw
#print axioms Response.QRS.Gram.Probe.output_pair_iff
#print axioms Response.QRS.Gram.Probe.Pair.iff_step
#print axioms Response.QRS.Gram.Probe.OutputFour.iff_step
#print axioms Response.QRS.Gram.Probe.OutputFour.contracts
#print axioms Response.QRS.Gram.raw_response
#print axioms Response.QRS.Gram.response_balance
#print axioms Response.QRS.Gram.response_energy
#print axioms Response.QRS.Reflection.complete_of_diagonal
#print axioms Response.QRS.Reflection.firm
#print axioms Response.QRS.Reflection.Origin.absolute
#print axioms Response.QRS.Reflection.lazy_positive
#print axioms Response.QRS.Reflection.Origin.poisson_one_step
#print axioms Response.QRS.Reflection.Origin.poisson_bounds
#print axioms Response.QRS.PaidPath.through_gate
#print axioms Response.QRS.PaidPath.Close.step
#print axioms Response.QRS.PaidPath.Close.fuse
#print axioms Response.QRS.PaidPath.Close.terminal
#print axioms Response.QRS.PaidPath.Msg.prior_raw
#print axioms Response.QRS.PaidPath.Msg.join_joint
#print axioms Response.QRS.PaidPath.Tree.eval_total
#print axioms Response.QRS.PaidPath.Tree.global_bound
#print axioms Response.QRS.PaidPath.Tree.root_error
#print axioms Response.QRS.PaidPath.Dyadic.Match.close
#print axioms Response.QRS.PaidPath.Dyadic.compress_one
#print axioms Response.QRS.PaidPath.Dyadic.tree_compressor
#print axioms Response.QRS.PaidPath.Dyadic.tuned_compressor
#print axioms Response.QRS.Corner.factor
#print axioms Response.QRS.Corner.bijective_of_witness
#print axioms Response.QRS.Corner.bijective_of_nontrivial
#print axioms Response.QRS.Corner.affine_return
#print axioms Response.QRS.Corner.affine_table
#print axioms Response.QRS.Corner.prime_exponent
#print axioms Response.QRS.Corner.prime_dimension
#print axioms Response.QRS.Corner.readings_test
#print axioms Response.QRS.Corner.readings_dichotomy
#print axioms Response.QRS.Corner.iter_greatest
#print axioms Response.QRS.Corner.finite_word_test
#print axioms Response.QRS.Corner.stable_separates
#print axioms Response.QRS.Corner.projected_test
#print axioms Response.QRS.Corner.projected_moves
#print axioms Response.QRS.Corner.prime_projected_test
#print axioms Response.QRS.Corner.core_least
#print axioms Response.QRS.Corner.compressed_word
#print axioms Response.QRS.Corner.compressed_rows_cols
#print axioms Response.QRS.Corner.compressed_classification
#print axioms Response.QRS.Corner.actual_compressed_classification
#print axioms Response.QRS.TreeStep.average_push
#print axioms Response.QRS.TreeStep.expand
#print axioms Response.QRS.TreeStep.one_generation
#print axioms Response.QRS.TreeStep.defect_norm
#print axioms Response.QRS.TreeStep.away_le_pairs
#print axioms Response.QRS.TreeStep.remainder_le
#print axioms Response.QRS.TreeStep.replica_remainder_le
#print axioms Response.QRS.TreeStep.one_generation_remainder
#print axioms Response.QRS.Nested.coarse_bary
#print axioms Response.QRS.Nested.trace_drop
#print axioms Response.QRS.Nested.test_change
#print axioms Response.QRS.Nested.pair_change
#print axioms Response.QRS.Nested.step_budget_of_block
#print axioms Response.QRS.Nested.inverse_step_of_quadratic
#print axioms Response.QRS.Nested.critical_scale
#print axioms Response.QRS.PairLoss.rectangle_loss
#print axioms Response.QRS.PairLoss.cutQuad_sign
#print axioms Response.QRS.PairLoss.actual_cut_loss
#print axioms Response.QRS.PairLoss.actual_cut_nonpos
#print axioms Response.QRS.FourDraw.recover_or
#print axioms Response.QRS.FourDraw.recover_parity
#print axioms Response.QRS.FourDraw.equilibrium_unique
#print axioms Response.QRS.FourDraw.uniform_gap
#print axioms Response.QRS.FourDraw.weighted_uniform_iff
#print axioms Response.QRS.FourDraw.absorber_penalty_pos
#print axioms Response.QRS.FourDraw.quadraticPenalty_vanish_cross
#print axioms Response.QRS.FourDraw.penalty_detect
#print axioms Response.QRS.FourDraw.tablePush_latin
#print axioms Response.QRS.FourDraw.tablePush_absorbing
#print axioms Response.QRS.FourDraw.table_penalty_detect
#print axioms Response.QRS.FourDraw.actual_table_penalty_detect
#print axioms Response.QRS.Corner.absorbing_constant
#print axioms Response.QRS.PaidPath.Boolean.product_bit
#print axioms Response.QRS.PaidPath.Boolean.pair_bit
#print axioms Response.QRS.PaidPath.Boolean.accept_bit
#print axioms Response.QRS.MomentWT.preservesOrder_iff
#print axioms Response.QRS.MomentWT.preserves_successes
#print axioms Response.QRS.Separated.expand
#print axioms Response.QRS.Separated.cancel
#print axioms Response.QRS.Separated.factor
#print axioms Response.QRS.Separated.table_closes
#print axioms Response.QRS.Separated.separates
#print axioms Response.QRS.Separated.forces_factors
#print axioms Response.QRS.Separated.factors_iff
#print axioms Response.QRS.Separated.weighted_eq
#print axioms Response.QRS.Separated.all_words
#print axioms Response.QRS.Separated.rows_iff
#print axioms Response.QRS.Separated.Rows.factors
#print axioms Response.QRS.Separated.conflict
#print axioms Response.QRS.Separated.equalBits_fails
#print axioms Response.QRS.Separated.paidBit_rows
#check Response.QRS.universal
#print axioms Response.QRS.merge_iff_unique_table
#print axioms Response.QRS.universal
#print axioms Response.QRS.MergeLaw.transport
#print axioms Response.QRS.MergeLaw.calibration
#print axioms Response.QRS.MergeLaw.coarse
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  for (name, info) in env.constants do
    if (`Response.QRS).isPrefixOf name && info.isTheorem then
      count := count + 1
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
        seen := seen.insert ax
  if count == 0 then throwError "No Response theorems found"
  logInfo m!"Checked axioms of {count} theorem declarations under Response. Found {seen.toArray}."

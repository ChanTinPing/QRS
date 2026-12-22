module

import all Response.QRS
import all Response.QRS.Coarse
import all Response.QRS.CriticalScale
import all Response.QRS.EvenStencil
import all Response.QRS.Examples
import all Response.QRS.Excess
import all Response.QRS.Foundation
import all Response.QRS.FourCorners
import all Response.QRS.FourCornersCore
import all Response.QRS.FourCornersPrime
import all Response.QRS.FourCornersRetract
import all Response.QRS.FourCornersWords
import all Response.QRS.FourDraw
import all Response.QRS.FourDrawAbsorption
import all Response.QRS.FourDrawTable
import all Response.QRS.Gram.Anchor
import all Response.QRS.Gram.Binary
import all Response.QRS.Gram.BinaryCall
import all Response.QRS.Gram.CalibratedConverse
import all Response.QRS.Gram.Chain
import all Response.QRS.Gram.Chart
import all Response.QRS.Gram.Core
import all Response.QRS.Gram.Exchange
import all Response.QRS.Gram.Experiments
import all Response.QRS.Gram.Growth
import all Response.QRS.Gram.Insertion
import all Response.QRS.Gram.Limits
import all Response.QRS.Gram.Observable
import all Response.QRS.Gram.Probe
import all Response.QRS.Gram.Projection
import all Response.QRS.Gram.RawConverse
import all Response.QRS.Gram.Reachable
import all Response.QRS.Gram.Reverse
import all Response.QRS.Gram.Scale
import all Response.QRS.Gram.Selected
import all Response.QRS.Gram.Stencil
import all Response.QRS.LazyReflection
import all Response.QRS.MinimumWordTable
import all Response.QRS.MomentBase
import all Response.QRS.MomentCheb
import all Response.QRS.MomentClosure
import all Response.QRS.MomentFinite
import all Response.QRS.MomentFoundation
import all Response.QRS.MomentQuotient
import all Response.QRS.MomentStencil
import all Response.QRS.MomentStencilLaw
import all Response.QRS.MomentTwoCopy
import all Response.QRS.MomentWitness
import all Response.QRS.NestedBudget
import all Response.QRS.PairLoss
import all Response.QRS.PoissonReflection
import all Response.QRS.Post
import all Response.QRS.Records
import all Response.QRS.Reflection
import all Response.QRS.RetentionOrder
import all Response.QRS.SeparatedCriterion
import all Response.QRS.SeparatedEquivalence
import all Response.QRS.SeparatedFreeze
import all Response.QRS.SeparatedGates
import all Response.QRS.SeparatedPath
import all Response.QRS.SeparatedRows
import all Response.QRS.SeparatedTests
import all Response.QRS.SeparatedWitness
import all Response.QRS.Transfer
import all Response.QRS.Transfer.BinomialProxy
import all Response.QRS.Transfer.DyadicReport
import all Response.QRS.Transfer.PaidPath
import all Response.QRS.Transfer.PaidTree
import all Response.QRS.Transfer.Replica
import all Response.QRS.Transfer.RootError
import all Response.QRS.Transfer.SparseReport
import all Response.QRS.TreeRemainder
import all Response.QRS.TreeStep
import all Response.QRS.Variance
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
  let mut named : Nat := 0
  let mut seen : NameSet := {}
  let modules := env.header.moduleNames.filter (fun n => (`Response.QRS).isPrefixOf n)
  unless modules.size == 74 do
    throwError "Expected 74 QRS modules, found {modules.size}"
  for (name, info) in env.constants do
    unless info.isTheorem do continue
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Response.QRS).isPrefixOf env.header.moduleNames[idx]! do continue
    count := count + 1
    if (`Response.QRS).isPrefixOf name then named := named + 1
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
      seen := seen.insert ax
  if count == 0 then throwError "No QRS theorems found"
  logInfo m!"Audited {count} theorems from {modules.size} QRS modules, {named} with QRS names. Found {seen.toArray}."

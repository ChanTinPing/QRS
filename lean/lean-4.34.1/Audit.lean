module

public import Response
public import Lean.Util.CollectAxioms
@[expose] public section

/-! The names below include reductions. Read the displayed types as well
as the axiom reports before attributing a theorem to a paper. Run `audit_all.py`
to check the private and auxiliary declarations in every Response module. -/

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
#print axioms Response.Observation.log_price
#print axioms Response.SAT.site_log_price
#print axioms Response.SAT.Frame.priced_lists
#print axioms Response.SAT.Frame.cap_positions
#print axioms Response.SAT.Frame.cap_sound
#print axioms Response.SAT.Frame.priced_box
#print axioms Response.SAT.Frame.accumulated_checked
#print axioms Response.SAT.Frame.tail_bound
#print axioms Response.SAT.Frame.dust_bound
#print axioms Response.SAT.Frame.MovingGrid.rows
#print axioms Response.SAT.Frame.priced_chosen
#print axioms Response.SATModel.Field.Mobius.isometry
#print axioms Response.SATModel.Field.Mobius.test_near
#print axioms Response.SAT.Disk.Geo.surplus
#print axioms Response.SAT.Disk.Geo.image_near
#print axioms Response.SAT.Disk.Geo.selected
#print axioms Response.SAT.Disk.Geo.reference_pair
#print axioms Response.SAT.Disk.Geo.reference_single
#print axioms Response.SAT.Disk.Geo.priced_selected
#print axioms Response.SAT.Frame.mini_near
#print axioms Response.SAT.Frame.Horner.charge_sound
#print axioms Response.SAT.Frame.Horner.loss_sound
#print axioms Response.SAT.Frame.Horner.grid_h
#print axioms Response.SAT.Frame.Margin.all_checked
#print axioms Response.SAT.Frame.Margin.continuous
#print axioms Response.SAT.Frame.Diag.price_false
#print axioms Response.SAT.Frame.Diag.price_true
#print axioms Response.SAT.Frame.GridMenu.panel_eq
#print axioms Response.SAT.Frame.Diag.all_rows
#print axioms Response.SAT.Frame.Diag.certified
#print axioms Response.SAT.Frame.actual_grid
#print axioms Response.SAT.Frame.selected_grid
#print axioms Response.SAT.Frame.verified_prices
#print axioms Response.SAT.Frame.ArmRows.rows
#print axioms Response.SAT.Frame.flat_bound
#print axioms Response.SAT.Frame.split_price
#print axioms Response.SAT.Frame.sq_price
#print axioms Response.SAT.Frame.group_charge
#print axioms Response.SAT.Frame.shared_extra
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
#print axioms Response.SATModel.Field.contraction
#check Response.QRS.universal
#print axioms Response.QRS.merge_iff_unique_table
#print axioms Response.QRS.universal
#print axioms Response.QRS.MergeLaw.transport
#print axioms Response.QRS.MergeLaw.calibration
#print axioms Response.QRS.MergeLaw.coarse

#print Response.SumFree.Bennett
#check Response.SumFree.bennett
#print axioms Response.SumFree.bennett
#print axioms Response.SumFree.terminal_interval_even
#print axioms Response.SumFree.link_representation_tail
#print axioms Response.SumFree.bennett_of_checked_searches
#print axioms Response.Cube.from_constructions
#print axioms Response.Regular.strict_sign
#print axioms Response.Regular.onePoint_of_sides
#print axioms Response.ER.inclusion_exclusion
#print axioms Response.ER.strict_kernel
#print axioms Response.ER.optimal_fixed_point_exists
#print axioms Response.ER.identify
#print axioms Response.ER.subexponential

#check Response.SumFree.bennett_of_checked_searches
#check Response.Cube.from_constructions
#check Response.Regular.onePoint_of_sides
#check Response.ER.optimal_fixed_point_exists
#print axioms Response.ER.global_minimum
#check Response.ER.global_minimum
#print axioms Response.ER.variational_branch
#print axioms Response.ER.variational_zero
#print axioms Response.ER.dyadic_comparison
#print axioms Response.Regular.from_operator
#check Response.Regular.from_operator
#check Response.ER.variational_branch
#check Response.ER.variational_zero
#check Response.ER.largeColourThreshold

#print axioms Response.ER.above_threshold
#check Response.ER.above_exponential
#check Response.ER.Cut.compare
#print axioms Response.ER.Cut.level_error

#check Response.Cube.from_executions
#check Response.Regular.onePoint_of_estimates
#check Response.SumFree.bennett_of_spectral_host
#print axioms Response.ER.Probe.three_colours
#check Response.ER.Probe.three_colours
#print Response.ER.Probe.Mass

#print axioms Response.ER.Delay.transfer
#check Response.ER.Delay.transfer
#check Response.ER.Delay.delay

#print axioms Response.ER.Delay.binomial
#print axioms Response.ER.threshold_of_pair_counts
#print axioms Response.ER.Profile.profile
#check Response.ER.Profile.affordable
#check Response.ER.threshold_of_pair_counts
#print Response.ER.PairCounts

#print axioms Response.Cube.johnson_pinto
#print axioms Response.Cube.Sequential.uniform_order
#print axioms Response.Cube.Sequential.johnson_pinto_steps
#print Response.Cube.Sequential.JohnsonPintoSteps
#check Response.Cube.Sequential.johnson_pinto_steps
#print axioms Response.ER.Info.decreasing
#print axioms Response.ER.Branching.alternate
#print axioms Response.SumFree.bennett_of_cycles

#print axioms Response.ER.Warning.Net.bound_pairs
#print axioms Response.ER.of_warnings
#print Response.ER.WarningCounts
#check Response.ER.of_warnings

#print axioms Response.Overlap.mixed
#print axioms Response.Overlap.peak
#check Response.Overlap.mixed
#print axioms Response.Zigzag.full_sequence
#check Response.Zigzag.full_sequence
#print Response.Zigzag.Phases
#print Response.Zigzag.Conjecture10

#print axioms Response.Zigzag.tracking
#print axioms Response.Zigzag.endpoint_upper
#print axioms Response.Zigzag.interval
#check Response.Zigzag.of_phases
#check Response.Zigzag.interval

#print axioms Response.Zigzag.Packing.compare
#print axioms Response.Zigzag.Packing.loss
#print axioms Response.Zigzag.matching_interval
#check Response.Zigzag.Packing.compare
#check Response.Zigzag.matching_interval

#print axioms Response.Zigzag.Peak.small_intervals
#print axioms Response.Zigzag.Peak.rare
#print axioms Response.Zigzag.peak_zero
#print axioms Response.Zigzag.peak_one
#check Response.Zigzag.Peak.small_intervals

#print axioms Response.Zigzag.Peak.windows
#print axioms Response.Zigzag.Tilt.windows
#print axioms Response.Zigzag.Tilt.left
#print axioms Response.Zigzag.Tilt.right
#check Response.Zigzag.Tilt.endpoint
#print Response.Zigzag.Tilt.Comparison

#print axioms Response.ER.Channel.fixed
#print axioms Response.ER.Posterior.transfer
#print axioms Response.ER.Pins.budget
#print axioms Response.ER.Pins.dichotomy
#check Response.ER.Channel.fixed
#print Response.ER.Channel.Near

#print axioms Response.Overlap.gap
#print axioms Response.Overlap.Shift.gap
#print axioms Response.ER.Reverse.stability
#check Response.Overlap.Shift.gap
#print Response.Overlap.Window

#print axioms Response.ER.Profile.mixed_rate
#print axioms Response.Observation.tuple_pins
#print axioms Response.Observation.perturbation
#print axioms Response.Observation.compare_entropy
#print axioms Response.SAT.calibrated
#print axioms Response.SAT.no_gain
#check Response.SAT.no_gain
#print axioms Response.Regular.uniform_low_overlap

#print axioms Response.SAT.marked
#print axioms Response.Zigzag.Tilt.mix_windows
#print axioms Response.Zigzag.Tilt.lower_side
#print axioms Response.Zigzag.Peak.linear_anti
#print axioms Response.Zigzag.Replica.Root.lower_side
#print axioms Response.Zigzag.Replica.Root.critical_side
#check Response.Zigzag.Replica.of_three
#print axioms Response.Zigzag.Replica.of_three
#print axioms Response.Zigzag.Replica.of_two
#print axioms Response.Regular.pruned_second

#print axioms Response.SAT.admissible
#print axioms Response.SAT.site_right
#print axioms Response.SAT.edge_right
#print axioms Response.SAT.score_cont
#print axioms Response.SAT.no_gain_of_edge

#print axioms Response.SAT.stationary_maximum
#print axioms Response.SAT.no_gain_of_regions
#check Response.SAT.stationary_maximum
#check Response.SAT.no_gain_of_regions

#check Response.Regular.subexponential_colourability
#print axioms Response.Regular.subexponential_colourability
#check Response.SAT.Reflection.whole_step
#print axioms Response.SAT.Reflection.whole_step
#print axioms Response.SAT.Reflection.two_pole_price
#print axioms Response.SAT.Reflection.reveal_bound
#print axioms Response.SAT.Disk.replacement
#print axioms Response.SAT.Barrier.Test.boundary
#print axioms Response.SAT.Barrier.integrate
#print axioms Response.SAT.End.blind_fixed
#print axioms Response.SAT.End.full_fixed
#check Response.SAT.End.reveal_at_zero
#print axioms Response.SAT.End.reveal_at_zero

#check Response.SAT.Green.tested_of_proxy
#print axioms Response.SAT.Disk.Geo.passed
#print axioms Response.SAT.Disk.Geo.schur
#print axioms Response.SAT.Green.pair_formula
#print axioms Response.SAT.Green.single_formula
#print axioms Response.SAT.Green.full_pair
#print axioms Response.SAT.Green.full_single
#check Response.SAT.Green.prices
#print axioms Response.SAT.Green.prices
#print axioms Response.SAT.Frame.moving
#print axioms Response.SAT.Frame.sampled
#print axioms Response.SAT.Frame.ref_total
#print axioms Response.SAT.Frame.pay_law
#print axioms Response.SAT.Frame.moving_price
#print axioms Response.SAT.Frame.Profile.budget
#check Response.SAT.Frame.priced
#print axioms Response.SAT.Frame.priced
#print axioms Response.SAT.Frame.split_arm
#print axioms Response.SAT.Frame.tail_total

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let own := (`Response).isPrefixOf
  let modules := env.header.moduleNames.filter own
  let fullModules := env.header.importAllModules.filter (fun m => own m.module)
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  let mut privateTheorems : Nat := 0
  let mut namespaceTheorems : Nat := 0
  let mut seen : NameSet := {}
  unless !modules.isEmpty do
    throwError "No Response modules were imported"
  -- Public imports can represent theorems as axioms. Inspect every
  -- declaration from these modules, including names outside their namespace.
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless own env.header.moduleNames[idx]! do continue
    count := count + 1
    if info.isTheorem then
      theorems := theorems + 1
      if isPrivateName name then
        privateTheorems := privateTheorems + 1
      if own name then
        namespaceTheorems := namespaceTheorems + 1
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} (in {env.header.moduleNames[idx]!}) depends on {ax}"
      seen := seen.insert ax
  if count == 0 then throwError "No Response declarations found"
  logInfo m!"Audited {count} visible declarations from {modules.size} Response modules ({fullModules.size} with private imports). They include {theorems} theorems ({privateTheorems} private, {namespaceTheorems} with Response names). Found {seen.toArray}."

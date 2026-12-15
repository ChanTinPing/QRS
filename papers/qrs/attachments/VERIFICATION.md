# QRS verification

[Paper](../qrs.pdf) · [Library entry](../../../lean/lean-4.34.1/Response/QRS.lean) · [Axiom inspection](../../../lean/lean-4.34.1/Audit.lean) · [Reproduction](../../../VERIFICATION.md#main-project-and-qrs) · [All projects](../../../VERIFICATION.md)

## Verification index

[Representation](#representation-and-calibration) · [Moments](#moment-preservation) · [Error propagation](#error-propagation) · [Gram comparisons](#gram-comparisons) · [Converses](#gram-converses) · [Logarithmic costs](#logarithmic-costs-and-reflection) · [Finite tables](#finite-tables-and-decoders) · [Steps toward the tree limit](#steps-toward-the-tree-limit) · [Build record](#build-record)

The tables list each step’s hypotheses and Lean declarations. Names in the tables have the prefix `Response.QRS`. The elementary probability identities fix the conventions used by the applications.

### Representation and calibration

[Query–Response Systems](../README.md) are checked separately from the seven applications. [The finite library](../../../lean/lean-4.34.1/Response/QRS.lean) proves the representation from the merging rule, its converse, uniqueness of the table, preservation under products of record randomizations, a necessary and sufficient joint-mass test, and calibration after selection. The finite theorem allows different input alphabets.

The same entry checks [exact preservation and two-copy error](../../../lean/lean-4.34.1/Response/QRS/MomentFoundation.lean) for a single frozen-background insertion, the [tensor remainder](../../../lean/lean-4.34.1/Response/QRS/Transfer/RootError.lean), and [nonexpansion](../../../lean/lean-4.34.1/Response/QRS/Gram/Growth.lean) under a positive form, adjoint insertions and growth bounds.

| Step | Direct input | Lean declarations |
|---|---|---|
| Representation and realization | Additivity in a single replaceable slot at a time, nonnegative masses | `merge_iff_unique_table`, `realizeColumn_total`, `realize_weighted` |
| Universal replacement | Completed masses at one coarse record, arbitrary nonnegative weights on fine records | `universal`, `MergeLaw.joint_transport` |
| Product randomization | Slot kernels, each row summing to one for stochastic routing | `MergeLaw.transport`, `route_sum` |
| Selected posterior | Positive total on the coarse record | `calibrated`, `MergeLaw.coarse`, `MergeLaw.calibration` |
| Errors and strict gain | Substochastic response for the raw error, selected barycentre for precision | `excess_iff`, `excess_push`, `variance`, `strict_gain` |
| Binary examples | Displayed joint laws | `Examples.marginals`, `Examples.diagonal`, `Examples.selection` |

### Moment preservation

The moment classification uses finite experiments. The binary moment lemma permits finite measures on the unit interval.

The [retention-order characterization](../../../lean/lean-4.34.1/Response/QRS/RetentionOrder.lean) proves that, for a nonconstant posterior map, a positive selection weight preserves the order-$k$ summary across all finite matched experiments exactly when it is proportional to the $k$th power of the fee. The paper's converse restricted to a single interior summary is separate. The unbounded-degree calculations in the applications use separate proofs of integrability and limiting statements.

[Whole-gate moment preservation](../../../lean/lean-4.34.1/Response/QRS/SeparatedGates.lean) proves sufficiency when the survival fee factors onto slots independent of the answering records. Matching the answering moments through order $k$ gives the complete selected ordered law through order $k$. The two fee-only experiments may have different positive mean fees.

[The fixed-prior converse and the ungrouped forward theorem](../../../lean/lean-4.34.1/Response/QRS/SeparatedEquivalence.lean) verify the characterization for every fixed order $k\ge2$, testing only two-draw agreement on a finite common-support family. [The division-free row test](../../../lean/lean-4.34.1/Response/QRS/SeparatedRows.lean) checks equality by cross-products on positive rows, marks fee dependence using all rows including zeros, and supplies both passing and failing binary tables. The illustrative numerical gap for two explicit report laws is separate.

| Step | Direct input | Lean declarations |
|---|---|---|
| Ordered completion test | Matching powers up to the number of copies | `unitMomentMatch_pattern` |
| Exact preservation | One unfrozen slot, full-support prior, nonzero response, $k\ge 2$ | `MomentWT.frozen_columns`, `MomentWT.closesAt_iff`, `MomentWT.exists_finite_separation` |
| Whole-gate exact moment preservation | Raw nonnegative table; mark fees using all rows, compare normalized answers only on positive rows in each unmarked fiber | `Separated.rows_iff`, `Separated.Rows.factors`, `Separated.conflict`, `Separated.all_words` ([Lean](../../../lean/lean-4.34.1/Response/QRS/SeparatedRows.lean)) |
| Exact order-preserving selection | Positive fees and weights, nonconstant posterior map, all finite experiments with matched order-$k$ summaries | `MomentWT.preservesOrder_iff`, `MomentWT.preserves_successes` |
| Approximate preservation | Matching moments and an upper bound on the mass | `MomentWT.twoCopy_tv_le` |
| Tensor remainder | Finite probability vectors | `Transfer.copy_error` |

### Error propagation

The [finite paid-path lemma](../../../lean/lean-4.34.1/Response/QRS/Transfer/PaidPath.lean) transports a relative readout error through a fixed nonnegative gate with independent side records, proves normalization does not worsen it, and adds budgets for two independent child replacements. The [finite paid-tree theorem](../../../lean/lean-4.34.1/Response/QRS/Transfer/PaidTree.lean) uses these compositions to preserve the exact prior and prove terminal total variation at most $N\eta$ on an $N$-node valid binary tree, given a local `Close` certificate of budget $\eta$ for each normalized input. It also verifies the joint selection law and the three Boolean gate tables used in the SAT decomposition.

[The dyadic binary compression theorem](../../../lean/lean-4.34.1/Response/QRS/Transfer/SparseReport.lean) discharges those local certificates for finite binary messages. With integers $d,R\ge0$, one compressor preserves the prior exactly, uses at most $2(d+3)(4(R+d+1)+2)+1$ records per node, and has root error at most $N2^{-d}$ for all readouts of at most $R+1$ replicas on any valid finite binary tree. The proof is noncomputable. It gives no executable construction or running-time bound. The [3-SAT threshold proof](../../sat3/attachments/VERIFICATION.md) is separate.

| Step | Direct input | Lean declarations |
|---|---|---|
| Paid replacement along a finite path | Common total agreement and a relative error for all nonnegative continuations; side records independent in a merge | `PaidPath.through_gate`, `PaidPath.Close.step`, `PaidPath.Close.fuse`, `PaidPath.Close.trans`, `PaidPath.Close.terminal` |
| Local replacement on a finite binary tree | Independent children, positive original gate fees, and a supplied local `Close` certificate on every normalized input; no bound on the size or cost of constructing a compressed report | `PaidPath.Msg.join_joint`, `PaidPath.Tree.global_bound`, `PaidPath.Tree.root_error`, and the three `PaidPath.Boolean` gate identities ([strict check, private provenance](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7683924718)) |
| Bounded binary reports on a finite tree | Arbitrary finite binary messages and a valid independent-child tree; one noncomputable compressor works across trees and replica counts up to a fixed maximum | `PaidPath.Dyadic.Match.close`, `PaidPath.Dyadic.compress_one`, `PaidPath.Dyadic.tree_compressor`, `PaidPath.Dyadic.tuned_compressor` ([strict check, private provenance](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7684085944)) |

### Gram comparisons

The record comparison permits any record space with finite test lists.

The [raw comparison](../../../lean/lean-4.34.1/Response/QRS/Gram/Projection.lean) proves nonexpansion by deleting Gram coordinates, and the [actual 3-SAT common insertion](../../../lean/lean-4.34.1/Response/SATModel/Gram.lean) calls it directly. The [finite selected chart comparison](../../../lean/lean-4.34.1/Response/QRS/Gram/Selected.lean) also checks calibration with multiple prior labels and zero report weights. The [finite matrix criterion](../../../lean/lean-4.34.1/Response/QRS/Gram/Insertion.lean) derives both comparisons and the exact selected reweighting from the two anchored matrix tests. The finite raw converse under the terminal guard and nondegeneracy hypotheses is in Lean. The extension to general prior laws remains a mathematical proof.

| Step | Direct input | Lean declarations |
|---|---|---|
| Record comparison (reverse path) | Positive form, adjoint insertions and growth control | `Gram.positive_chart`, `Gram.Positive.nonexpansive` |
| Record comparison (projection path) | Two normalized charts with a positive Gram coordinate increment between them | `Gram.powers_project`, `Gram.log_project`; `Response.SATModel.Field.contraction` applies it |
| Finite selected comparison | Chart on two sets of records, conditional calibration for each prior label, and coordinate projections in the prior and posterior factors | `Gram.balance_chart`, `Gram.center_channel`, `Gram.selected_project` |
| Finite response from matrices | Positive scale for the pulled-back output, two positive semidefinite tests with an anchor, positive prior diagonals and calibration for the selected comparison | `Gram.anchor_iff`, `Gram.raw_response`, `Gram.response_balance`, `Gram.response_energy` |
| Binary hard/free insertion | Compatibility rejects exactly hard/hard; with hard first and nonzero determinant, two scalar inequalities characterize the existence of the free-anchored PSD pair | `Gram.Binary.test_iff` ([Lean](../../../lean/lean-4.34.1/Response/QRS/Gram/Binary.lean)); exchanging hard and free preserves total record mass but can strictly increase both the raw and calibrated selected energies ([strict examples](../../../lean/lean-4.34.1/Response/QRS/Gram/Exchange.lean)) |
| A chain of frozen Gram comparisons | One positive PSD increment per step and a rank-one guard only at the last table; the actual record orientation or calibration is checked at the endpoints | `Gram.Step.comp`, `Gram.Step.raw`, `Gram.Step.selected`, `Gram.Step.weights_comp` ([Lean](../../../lean/lean-4.34.1/Response/QRS/Gram/Chain.lean)) |
| The allowable Gram scales | Compare the quadratic ratio on positive and negative directions of an indefinite old form. A positive scale needs a positive upper endpoint, not merely nonnegativity on the old null cone. | `Gram.Scale.order_iff`, `Gram.Scale.positive_iff`, `Gram.Scale.step_iff` ([Lean](../../../lean/lean-4.34.1/Response/QRS/Gram/Scale.lean)); final guard and actual endpoint checks are separate |

### Gram converses

[The Gram probe coefficient theorem](../../../lean/lean-4.34.1/Response/QRS/Gram/Probe.lean) upgrades finite directional bounds on the coefficient sequence to the unit bound under the stated nondegeneracy and guard conditions. The [finite raw converse](../../../lean/lean-4.34.1/Response/QRS/Gram/RawConverse.lean) extracts this bound from actual positive centered lists and proves the equivalence with a positive matrix scale under the terminal guard and nondegeneracy hypotheses. [The finite selected converse](../../../lean/lean-4.34.1/Response/QRS/Gram/CalibratedConverse.lean) also proves the equivalence for calibrated experiments at one strictly interior prior, with the required endpoint positivity and physical reweighting.

[The reachable-output version](../../../lean/lean-4.34.1/Response/QRS/Gram/Observable.lean) derives the guard on the pullback from the stated two- or four-column nonnegativity tests. It still needs its base-point and nondegeneracy hypotheses, and comparison boundedness is tested on all finite lists. The rank-one exception and integration over general prior laws are separate.

| Step | Direct input | Lean declarations |
|---|---|---|
| No intermediate amplification at the coefficient level | The centered probe coefficient family is bounded on each line, with a terminal guard and a nondegenerate pullback | `Gram.Probe.terminal`, `Gram.Probe.dichotomy` ([Lean](../../../lean/lean-4.34.1/Response/QRS/Gram/Probe.lean)); analytic extraction from finite differences is mathematical |

### Logarithmic costs and reflection

The [calibrated logarithmic price](../../../lean/lean-4.34.1/Response/Observation/LogPrice.lean) and [its 3-SAT two-arm use](../../../lean/lean-4.34.1/Response/SAT/LogPrice.lean) prove integrability and the nonnegative centered series from an integrable prior log price. The stationarity derivative and numerical sign estimates require separate arguments.

[Reflection](../../../lean/lean-4.34.1/Response/QRS/Reflection.lean) proves the alternating mixed finite-difference Gram inequalities from a reflected positive kernel and a single-mark growth budget. The full Poisson-star application and its limiting arguments are not part of this Lean check.

| Step | Direct input | Lean declarations |
|---|---|---|
| Calibrated logarithmic price | Equal prior-weighted live masses; integrable negative log of the prior live mass | `Response.Observation.log_price`; `Response.SAT.site_log_price` applies it to the two-arm law |
| Reflected finite differences | Positive translated Gram form and a linear bound on single-mark diagonals along every ray | `Reflection.complete_of_diagonal`, `Reflection.firm` (algebraic feedback step) |
| Poisson reflection | Origin count reflection and a linear absolute diagonal budget | `Reflection.Origin.poisson_bounds`, `Reflection.Origin.poisson_one_step`; abstract Poisson sum, not a formal instantiation of the SAT marked process |
| Re-centering the logarithmic Gram geometry | Log kernel $-\log(1-pq)$ on $(-1,1)$ with a Möbius reflection centered at the image of zero | `SATModel.Field.Mobius.isometry`, `SATModel.Field.Mobius.test_near` ([Lean](../../../lean/lean-4.34.1/Response/SAT/GIsometry.lean)); connecting the particular 3-SAT rows is separate |

### Finite tables and decoders

[The finite four-corner algebra](../../../lean/lean-4.34.1/Response/QRS/FourCorners.lean) checks universal factorization, recognition of the full additive quotient from a nonconstant witness, and joint affine coordinates for supplied Latin tables and permitted relabelings under pair transitivity. [The prime-field extension](../../../lean/lean-4.34.1/Response/QRS/FourCornersPrime.lean) verifies the prime exponent and reading-space dimension test for the supplied tables.

[The finite word test and retract bridge](../../../lean/lean-4.34.1/Response/QRS/FourCornersRetract.lean) also certify the equivalence with bounded-round pullback filtering on supplied finite raw tables, assuming word reachability of unordered pairs and a nontrivial word retract. Under the nontrivial-quotient hypothesis, [the minimum stable family](../../../lean/lean-4.34.1/Response/QRS/FourCornersCore.lean) is least by inclusion. The extraction of such a retract and the propagation and synchronization limits in the probabilistic network remain separate.

[Four-copy decoder algebra](../../../lean/lean-4.34.1/Response/QRS/FourDraw.lean) verifies parameter recovery and uniqueness conditional on the stated rank-two equilibrium, and characterizes equality in the finite-alphabet disagreement bound. [Minimum-word table classification](../../../lean/lean-4.34.1/Response/QRS/MinimumWordTable.lean) obtains the Latin-or-absorbing alternatives from a supplied minimum-rank typed-word retract and actual sections.

| Step | Direct input | Lean declarations |
|---|---|---|
| Four-corner rigidity | Supplied tables stable under pair-transitive relabelings, one Latin table, and a nonconstant scalar witness | `Corner.factor`, `Corner.bijective_of_witness`, `Corner.affine_table` ([quotient](../../../lean/lean-4.34.1/Response/QRS/FourCorners.lean)), `Corner.prime_projected_test` ([finite original-table test](../../../lean/lean-4.34.1/Response/QRS/FourCornersRetract.lean)); existence of the retract from the general network and the limits are separate |
| Four-copy decoder | Given the rank-two critical equilibrium identities, or a finite common alphabet for the separate uniformity diagnostic | `FourDraw.recover_or`, `FourDraw.recover_parity`, `FourDraw.equilibrium_unique`, `FourDraw.uniform_gap`, `FourDraw.weighted_uniform_iff` ([Lean](../../../lean/lean-4.34.1/Response/QRS/FourDraw.lean)) and a [strict local absorber diagnostic](../../../lean/lean-4.34.1/Response/QRS/FourDrawTable.lean) with the four local response laws derived from the compressed tables; excludes the random-tree limiting equations themselves |

### Steps toward the tree limit

[The finite independent-record tree step](../../../lean/lean-4.34.1/Response/QRS/TreeStep.lean) proves the exact expansion by opened slot subsets for a given observed gate, with no asymptotic input. [Its fixed-arity remainder bound](../../../lean/lean-4.34.1/Response/QRS/TreeRemainder.lean) controls the terms with three or more opened slots by $2^m(2\epsilon)^3$ using only genuine child disagreement masses. Summation over unbounded random arity requires a separate argument.

[Nested finite posterior variance](../../../lean/lean-4.34.1/Response/QRS/NestedBudget.lean) turns an actual block trace budget into a one-step observation bound, and [the scalar critical clock](../../../lean/lean-4.34.1/Response/QRS/CriticalScale.lean) derives $nX_n\to B^{-1}$ from a positive sequence tending to zero with normalized decrement tending to $B>0$.

[The local two-slot loss](../../../lean/lean-4.34.1/Response/QRS/PairLoss.lean) derives the squared-rectangle formula from two actual child pair defects and characterizes strict local loss. Proving the required alignment, weighting, and normalized decrement for the actual critical tree remains separate.

### Build record

The [finite QRS aggregate](../../../lean/lean-4.34.1/Response/QRS.lean) ([private provenance](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7685076072)) passed strict Lean 4.34.1 module compilation and a fresh independent `import Response.QRS` at `3043edab9e9853d88c504d2e1553dfb6b28f585a` (80 modules, zero warnings and errors). This check excludes `Audit.lean`, a whole-release build, and application-level completeness.

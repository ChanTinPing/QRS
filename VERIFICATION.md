# Verification guide

[Collection](README.md) · [Lean projects](lean/README.md) · [Reproduction routes](#reproduction) · [Release checks](#release-acceptance)

**Research verification** records checks on the original commits. **Release replay** rebuilds the sources in this export. Links marked **private provenance** point to historical receipts; the replay commands use the files linked here.

## Coverage

Lean verification is recorded for all seven application endpoints. The 3-SAT release sources passed a clean build. The other six application rows link to their research checks and export replay instructions.

| Paper | What was checked | Release replay or next check |
|---|---|---|
| [QRS](papers/qrs/attachments/VERIFICATION.md#verification-index) | [Finite library](lean/lean-4.34.1/Response/QRS.lean): selected results, each with its stated hypotheses. | Compare the paper’s final claims with the [checked declarations](#theory) before the export replay. |
| [Triangle removal](papers/triangle-removal/README.md) | Lean 4.19: [maximum codegree and critical sampling](lean/lean-4.19.0/README.md); [whole-graph separation and kernel receipts](lean/lean-4.19.0/Continuation/checks/README.md). | Fresh replay of the exported project. Wider sampling extensions are separate. |
| [Sum-free](papers/sumfree/README.md) | [Original process](lean/lean-4.34.1/Response/SumFree/Core.lean), [leading constant](lean/lean-4.34.1/Response/SumFree.lean). | [Replay from the export](#greedy-processes). |
| [Cube](papers/cube/README.md) | [Original process](lean/lean-4.34.1/Response/Cube/Legal.lean), [two-sided order bound](lean/lean-4.34.1/Response/Cube/UniformStep.lean). | No further estimate is assumed. [Replay](#greedy-processes) in the exported tree. |
| [Regular](papers/regular/README.md) | [Research proof](papers/regular/attachments/VERIFICATION.md#full-original-model-research-theorem) for the original uniform simple graph. | [Sources and replay](lean/lean-4.34.1/proofs/regular/REPLAY.md) included. Rebuild from the export. The reference program is separate. |
| [ER](papers/er/README.md) | [Research proof](#sparse-colouring) for sufficiently large fixed colour counts. | [Sources and replay](lean/lean-4.34.1/proofs/er/PORTABLE-REPLAY.md) included. Rebuild from the export. |
| [Zigzag](papers/zigzag/README.md) | [Research proof](papers/zigzag/zigzag.pdf#page=5) for the full sequence. | [Sources and replay](lean/lean-4.34.1/proofs/zigzag/REPLAY.md) included. Rebuild from the export. |
| [Random 3-SAT](papers/sat3/README.md) | [Both strict sides](#random-3-sat) for the original model, checked end to end in Lean 4.34.1; no custom axioms. | [Clean Windows build passed](lean/lean-4.34.1/proofs/sat3/checks/windows-2026-12-15/README.md): 2,745 modules and nine axiom checks. [Arithmetic replay](papers/sat3/attachments/CHECKS.md) is a separate check. |

## Toolchain policy

Use one pinned Lean version and Mathlib commit for new work in the same project or release, sharing dependencies and checks. Coordinate upgrades within the project. Keep the existing Lean 4.19.0 triangle-removal verification separate from the main Lean 4.34.1 project to preserve its recorded build and provenance.

## Reproduction

There is no single command below that checks the whole release. Pick a route: [main project and QRS](#main-project-and-qrs) · [ER, regular and Zigzag](#graph-colouring-replays) · [3-SAT](#random-3-sat) · [triangle removal](#triangle-removal-lean-419) · [sum-free and cube](#greedy-processes).

### Main project and QRS

From the repository root, enter the Lean 4.34.1 project. Run the following with elan and Git. Mathlib is pinned by revision in [lakefile.toml](lean/lean-4.34.1/lakefile.toml).

```sh
cd lean/lean-4.34.1
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](lean/lean-4.34.1/Audit.lean) prints selected declaration types and axiom dependencies. The default Lake target does not run the [three colouring checks](#graph-colouring-replays). To inspect a result, look at both its hypotheses and the axioms used to prove it. It also traverses every theorem in the `Response` namespace and fails if any of them transitively depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

### Graph colouring replays

The export includes the [ER threshold](lean/lean-4.34.1/proofs/er/ERThreshold.lean), [regular-graph results](lean/lean-4.34.1/proofs/regular/DotRegularActualFinal.lean) and [Zigzag exponent bounds](lean/lean-4.34.1/proofs/zigzag/ZigzagConjecture10.lean), with 2,474 distinct Lean sources across the three dependency lists.

Keep the `lean/lean-4.34.1/` directory intact, including both `Response/` and `proofs/`. From that directory, use Python 3.10 or newer to check each source list, its hashes and the imports reachable from its endpoint. These checks do not need Git or Lean.

```sh
python3 proofs/verify.py er --plan-only
python3 proofs/verify.py regular --plan-only
python3 proofs/verify.py zigzag --plan-only
```

After preparing Mathlib as above, replace `--plan-only` with `-j 1` to compile each proof and audit the imported theorems against `propext`, `Classical.choice` and `Quot.sound`. Each paper permits warnings only for its own listed hashes of inherited sources. The [replay guide](lean/lean-4.34.1/proofs/README.md) lists the expected counts. To read the committed sources instead of the exported files, add `--rev HEAD` inside a Git checkout.

### Triangle removal (Lean 4.19)

Use the [triangle-removal replay guide](lean/lean-4.19.0/README.md) for the base proofs and the [separate continuation](lean/lean-4.19.0/Continuation/README.md) for the whole-graph comparison. The continuation uses a pinned source selection; the base build alone is not the continuation replay.

## Greedy processes

The two endpoints are `Response.SumFree.bennett : Response.SumFree.Bennett` and `Response.Cube.Sequential.johnson_pinto_steps : Response.Cube.Sequential.JohnsonPintoSteps`. Both use the rule that chooses uniformly among currently legal additions.

The cube proof first derives the [two-sided bound for uniform permutation inspection](lean/lean-4.34.1/Response/Cube/StarRun.lean). It then proves equality of terminal event probabilities with the direct stepwise process; this equality is what lets the second row use the original sampling law. The [four-cycle equivalence](lean/lean-4.34.1/Response/Cube/Cycles.lean) identifies the forbidden subgraphs in that law.

### Endpoint commands

Use [Lean 4.34.1](lean/lean-4.34.1/lean-toolchain) and the Mathlib revision in [`lakefile.toml`](lean/lean-4.34.1/lakefile.toml). From the repository root in a fresh clone:

```sh
cd lean/lean-4.34.1
lake exe cache get
lake build Response.SumFree
lake build Response.Cube.UniformStep
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Response.SumFree
import Response.Cube.UniformStep

#check Response.SumFree.bennett
#print axioms Response.SumFree.bennett
#check Response.Cube.Sequential.johnson_pinto_steps
#print axioms Response.Cube.Sequential.johnson_pinto_steps
LEAN
```

### Recorded verification

Both endpoint checks reported just `propext`, `Classical.choice` and `Quot.sound`. The Bennett receipt covers the core and combined entry rebuilt from an empty verification directory. The cube receipt covers the permutation theorem and the bridge to the direct stepwise law (136 project modules in that check). The defining and endpoint files in the two linked modules were compared byte for byte with the versions named by those receipts when preparing this guide. This is a record of the previous checks, not a claim of a new rebuild of the whole collection. The commands above reproduce the endpoint checks against the checkout being used.

## Release acceptance

1. **Review each paper.** Check the original experiment, quantifiers and hypotheses against the main statement. The introduction should identify the obstruction, the key step and the return to the original model.
2. **Trace the proof in this tree.** Every claimed QRS contribution and all seven original-model results need local theorem links, model definitions, complete proof dependencies, any certificate inputs, pinned toolchains and replay instructions at the same commit. The process toolbox is exposition, not another theorem.
3. **Replay from the export.** Use the documented toolchain for each build root. Require the intended statement and allowed axioms, not just a successful arithmetic run or a receipt from another branch. Any exception for upstream warnings must be tied to an included list of exact source hashes.

## Theory

The [finite QRS aggregate](lean/lean-4.34.1/Response/QRS.lean) ([private provenance](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7685076072)) passed strict Lean 4.34.1 module compilation and a fresh independent `import Response.QRS` at `3043edab9e9853d88c504d2e1553dfb6b28f585a` (80 modules, zero warnings and errors). This check excludes `Audit.lean`, a whole-release build, and application-level completeness.

The [paper’s index](papers/qrs/attachments/VERIFICATION.md#verification-index) matches the statements to their Lean declarations. The following details specify where each check stops.

[Query–Response Systems](papers/qrs/README.md) are checked separately from the seven applications. [The finite library](lean/lean-4.34.1/Response/QRS.lean) proves the representation from the merging rule, its converse, uniqueness of the table, preservation under products of record randomizations, a necessary and sufficient joint-mass test, and calibration after selection. The finite theorem allows different input alphabets. The same entry checks [exact preservation and two-copy error](lean/lean-4.34.1/Response/QRS/MomentFoundation.lean) for a single frozen-background insertion, the [tensor remainder](lean/lean-4.34.1/Response/QRS/Transfer/RootError.lean), and [nonexpansion](lean/lean-4.34.1/Response/QRS/Gram/Growth.lean) under a positive form, adjoint insertions and growth bounds.

A second [raw comparison](lean/lean-4.34.1/Response/QRS/Gram/Projection.lean) proves nonexpansion by deleting Gram coordinates, and the [actual 3-SAT common insertion](lean/lean-4.34.1/Response/SATModel/Gram.lean) now calls it directly. The [finite selected chart comparison](lean/lean-4.34.1/Response/QRS/Gram/Selected.lean) also checks calibration with multiple prior labels and zero report weights. The [finite matrix criterion](lean/lean-4.34.1/Response/QRS/Gram/Insertion.lean) derives both comparisons and the exact selected reweighting from the two anchored matrix tests. The finite raw converse under the terminal guard and nondegeneracy hypotheses is now in Lean; the extension to general prior laws remains a mathematical proof.

The [calibrated logarithmic price](lean/lean-4.34.1/Response/Observation/LogPrice.lean) and [its 3-SAT two-arm use](lean/lean-4.34.1/Response/SAT/LogPrice.lean) prove integrability and the nonnegative centered series from an integrable prior log price; they do not replace the stationarity derivative or the numerical sign estimates.

[Reflection](lean/lean-4.34.1/Response/QRS/Reflection.lean) proves the alternating mixed finite-difference Gram inequalities from a reflected positive kernel and a single-mark growth budget. This is the abstract theorem; the full Poisson-star application and its limiting arguments are not part of this Lean check.

The [finite paid-path lemma](lean/lean-4.34.1/Response/QRS/Transfer/PaidPath.lean) transports a relative readout error through a fixed nonnegative gate with independent side records, proves normalization does not worsen it, and adds budgets for two independent child replacements. The [finite paid-tree theorem](lean/lean-4.34.1/Response/QRS/Transfer/PaidTree.lean) uses these compositions to preserve the exact prior and prove terminal total variation at most $N\eta$ on an $N$-node valid binary tree, given a local `Close` certificate of budget $\eta$ for each normalized input. It also verifies the joint selection law and the three Boolean gate tables used in the SAT decomposition.

[The dyadic binary compression theorem](lean/lean-4.34.1/Response/QRS/Transfer/SparseReport.lean) discharges those local certificates for finite binary messages. With integers $d,R\ge0$, one compressor preserves the prior exactly, uses at most $2(d+3)(4(R+d+1)+2)+1$ records per node, and has root error at most $N2^{-d}$ for all readouts of at most $R+1$ replicas on any valid finite binary tree. This is a noncomputable existence proof, not an executable construction, a running-time bound, or a proof of the full random 3-SAT threshold.

The [retention-order characterization](lean/lean-4.34.1/Response/QRS/RetentionOrder.lean) proves that, for a nonconstant posterior map, a positive selection weight preserves the order-$k$ summary across all finite matched experiments exactly when it is proportional to the $k$th power of the fee. The paper's converse restricted to a single interior summary is separate. The unbounded-degree calculations in the applications use separate proofs of integrability and limiting statements.

[The finite four-corner algebra](lean/lean-4.34.1/Response/QRS/FourCorners.lean) checks universal factorization, recognition of the full additive quotient from a nonconstant witness, and joint affine coordinates for supplied Latin tables and permitted relabelings under pair transitivity. [The prime-field extension](lean/lean-4.34.1/Response/QRS/FourCornersPrime.lean) verifies the prime exponent and reading-space dimension test for the supplied tables. [The finite word test and retract bridge](lean/lean-4.34.1/Response/QRS/FourCornersRetract.lean) also certify the equivalence with bounded-round pullback filtering on supplied finite raw tables, assuming word reachability of unordered pairs and a nontrivial word retract. Under the nontrivial-quotient hypothesis, [the minimum stable family](lean/lean-4.34.1/Response/QRS/FourCornersCore.lean) is least by inclusion, not merely minimal. The extraction of such a retract and the propagation and synchronization limits in the probabilistic network remain separate.

[Four-copy decoder algebra](lean/lean-4.34.1/Response/QRS/FourDraw.lean) verifies parameter recovery and uniqueness conditional on the stated rank-two equilibrium, and characterizes equality in the finite-alphabet disagreement bound. [Minimum-word table classification](lean/lean-4.34.1/Response/QRS/MinimumWordTable.lean) obtains the Latin-or-absorbing alternatives from a supplied minimum-rank typed-word retract and actual sections; it does not assume that classification. [The finite independent-record tree step](lean/lean-4.34.1/Response/QRS/TreeStep.lean) proves the exact expansion by opened slot subsets for a given observed gate, with no asymptotic input. [Its fixed-arity remainder bound](lean/lean-4.34.1/Response/QRS/TreeRemainder.lean) controls the terms with three or more opened slots by $2^m(2\epsilon)^3$ using only genuine child disagreement masses; it does not justify summing over unbounded random arity. The [verification index](papers/qrs/attachments/VERIFICATION.md#verification-index) separates the local four-copy and critical-scale interfaces from the stochastic estimates needed for the tree limit. Two boundaries are now formalized: [nested finite posterior variance](lean/lean-4.34.1/Response/QRS/NestedBudget.lean) turns an actual block trace budget into a one-step observation bound, and [the scalar critical clock](lean/lean-4.34.1/Response/QRS/CriticalScale.lean) derives $nX_n\to B^{-1}$ from a positive sequence tending to zero with normalized decrement tending to $B>0$. [The local two-slot loss](lean/lean-4.34.1/Response/QRS/PairLoss.lean) derives the squared-rectangle formula from two actual child pair defects and characterizes strict local loss. Proving the required alignment, weighting, and normalized decrement for the actual critical tree remains separate.

[Whole-gate moment preservation](lean/lean-4.34.1/Response/QRS/SeparatedGates.lean) verifies sufficiency: factor the survival fee onto slots independent of the answering records, and matching the answering moments through order $k$ gives the complete selected ordered law through order $k$. The two fee-only experiments may have different positive mean fees. [The fixed-prior converse and the ungrouped forward theorem](lean/lean-4.34.1/Response/QRS/SeparatedEquivalence.lean) now verify the characterization for every fixed order $k\ge2$, testing only two-draw agreement on a finite common-support family. [The division-free row test](lean/lean-4.34.1/Response/QRS/SeparatedRows.lean) checks equality by cross-products on positive rows, marks fee dependence using all rows including zeros, and supplies both passing and failing binary tables. The illustrative numerical gap for two explicit report laws is separate.

[The Gram probe coefficient theorem](lean/lean-4.34.1/Response/QRS/Gram/Probe.lean) upgrades finite directional bounds on the coefficient sequence to the unit bound under the stated nondegeneracy and guard conditions. The [finite raw converse](lean/lean-4.34.1/Response/QRS/Gram/RawConverse.lean) now extracts this bound from actual positive centered lists and proves the equivalence with a positive matrix scale under the terminal guard and nondegeneracy hypotheses. [The finite selected converse](lean/lean-4.34.1/Response/QRS/Gram/CalibratedConverse.lean) also proves the equivalence for calibrated experiments at one strictly interior prior, with the required endpoint positivity and physical reweighting. [The reachable-output version](lean/lean-4.34.1/Response/QRS/Gram/Observable.lean) derives the guard on the pullback from the stated two- or four-column nonnegativity tests, rather than assuming it on the full output space. It still needs its base-point and nondegeneracy hypotheses, and comparison boundedness is tested on all finite lists, not only two or four columns. The rank-one exception and integration over general prior laws are separate.

## Sparse colouring

The pinned [research-branch theorem `er_threshold_location`](lean/lean-4.34.1/proofs/er/ERThreshold.lean) proves both strict sides for each sufficiently large fixed $k$, the fixed-size analogue, and the large-density one-point result. The zero and variational criterion are linked by the [branch and crossing proofs](papers/er/attachments/DENSITY.md). [Strict Lean 4.34.1 receipt (private provenance)](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7697168273); only the three standard axioms. At equality the one-point result confines the chromatic number to two adjacent values with high probability; it does not give the limiting colourability probability. No claim for $k=3$ or growing $k$.

For the [regular case](papers/regular/attachments/VERIFICATION.md), the proof on the research commit proceeds by direct pairing. Selected intermediate checks follow.

For both sparse colouring papers, [the mixed-overlap calculation](papers/shared/overlap.md) uses the same finite matrix inequality. [The ordinary row functional and its perturbation](lean/lean-4.34.1/Response/Overlap/FullGap.lean) now give the gap directly from the matrix entries in an explicit large-colour window. [Degree averaging](lean/lean-4.34.1/Response/ER/PoissonMatrix.lean) proves the same gap for the Poisson-weighted rows.

For ER, [the joint assignment count](lean/lean-4.34.1/Response/ER/ExtensionPairs.lean) controls the expected number of extension pairs at fixed histograms, and [mixed_rate](lean/lean-4.34.1/Response/ER/MixedRate.lean) identifies their limiting entropy bound. [The rate comparison](lean/lean-4.34.1/Response/ER/RateLimit.lean) allows the empirical laws to approach their limits and a sublinear number of conflicts. [The upper bound for mixed types](lean/lean-4.34.1/Response/ERLower.lean) now covers the actual degree profiles under the stated balance and tail hypotheses. These release-branch modules are intermediate steps; the pinned ER endpoint uses the physical word-kernel proof.

For ER, [the comparison of warning pairs with ordinary colouring pairs](lean/lean-4.34.1/Response/ER/Fibre.lean) includes simultaneous balance around the actual means. This particular intermediate interface takes its random-profile estimates as inputs. The supplementary [posterior route](papers/er/attachments/POSTERIOR.md) includes a finite pair-transfer inequality and [a high-information fixed-channel theorem](lean/lean-4.34.1/Response/ER/ChannelRate.lean).

The [fixed-block argument](papers/shared/fixed-block.md) shared by ER and 3-SAT now includes [conditional tuple decorrelation](lean/lean-4.34.1/Response/Observation/Tuple.lean), [multinomial smoothing](lean/lean-4.34.1/Response/Observation/Increment.lean) and [an entropy comparison for arbitrary binary encodings](lean/lean-4.34.1/Response/Observation/Hamming.lean) in Lean. These local results do not by themselves establish the full planted experiments. See the original-model endpoint below for the completed 3-SAT proof.

[Stationarity on a finite report table](lean/lean-4.34.1/Response/ERLower/QRSColourStationary.lean) assumes that the physical cavity output can be represented on that table. [Strict edge positivity on compact report spaces](lean/lean-4.34.1/Response/ERLower/QRSColourCompactStrict.lean) permits continuous priors and posteriors under the stated centering and separation conditions. The [endpoint values](lean/lean-4.34.1/Response/ERLower/QRSColourAnchor.lean) leave the other stationary laws to be controlled.

## Random 3-SAT

### Original-model endpoint

Lean verified `Response.SATModel.Boundary.strict_threshold_actual` end to end ([research receipt, private provenance](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7723055767)). For any integer clause-count sequence with `m(n) / n` tending to a nonnegative density, it proves satisfiability probability tending to one strictly below the selected zero and to zero strictly above it. It covers clauses on three distinct variables, sampled with or without replacement of signed clauses (identifying permutations), as well as the auxiliary independent-literal-slot model. The zero lies in the open interval `(4.2667842939638, 4.2667842940245)`. The theorem does not make a claim at equality. The separate floor and counting statements and the two explicit proper-model specializations are also checked.

The strict Lean 4.34.1 check used `warningAsError` and `autoImplicit=false` with previously verified dependency objects. All nine printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`; the graph realization and stationary sign bound are proved in the dependency closure, not supplied as theorem hypotheses or numerical oracles. This export includes the [actual threshold module](lean/lean-4.34.1/proofs/sat3/SATReverseThresholdActual.lean), the [independent acceptance statements](lean/lean-4.34.1/proofs/sat3/SATReleaseModelAudit.lean) and the [offline source preparation and replay](lean/lean-4.34.1/proofs/sat3/README.md) for the 2,745-module closure.

### Clean release build

The [Windows replay receipt](lean/lean-4.34.1/proofs/sat3/checks/windows-2026-12-15/README.md) records 2,745 successful project-module builds from an empty object directory, with Lean 4.34.1 and the pinned Mathlib. Nine axiom probes passed, with only `propext`, `Classical.choice` and `Quot.sound`. The release includes the replay fixes and the exact source closure from the validated revision.

### Selected proof components

[The numerical checks](papers/sat3/attachments/CHECKS.md) include the 13 reference programs, two input tables and the comparison of six moment tables. [The proof sources](papers/sat3/attachments/SOURCE-INDEX.md) give the corresponding mathematical argument. The checks below concern Lean declarations, not the success of those programs.

[The Poisson update](lean/lean-4.34.1/Response/SAT/Positive.lean) preserves calibration at a regular stationary scalar law. [The marked-slot calculation](lean/lean-4.34.1/Response/SAT/Inserted.lean) handles zero weights. [Gram](lean/lean-4.34.1/Response/SAT/Gram.lean) derives the positive series from the clause entropy. [Stationarity](lean/lean-4.34.1/Response/SAT/Optimize.lean) is proved from the full functional for a regular nontrivial stationary prior, including the [Poisson derivative](lean/lean-4.34.1/Response/SAT/Path.lean), the [clause derivative](lean/lean-4.34.1/Response/SAT/Cubic.lean) and [continuity](lean/lean-4.34.1/Response/SAT/Cont.lean). [Reflection](papers/sat3/attachments/sign/REFLECTION.md) gives a shorter comparison.

The [finite kernel](lean/lean-4.34.1/Response/SAT/Cross.lean), [independent averaging](lean/lean-4.34.1/Response/SAT/Family.lean), [two Poisson derivatives](lean/lean-4.34.1/Response/SAT/Insert.lean), [cancellation by calibration](lean/lean-4.34.1/Response/SAT/Remove.lean), [score comparison between stationary channels](lean/lean-4.34.1/Response/SAT/Scores.lean), [two-direction correction given scalar and endpoint estimates](lean/lean-4.34.1/Response/SAT/Improved.lean) and [two-stage null replacement for finite mixtures](lean/lean-4.34.1/Response/SAT/Compare.lean) are proved.

[Whole-step ascent](lean/lean-4.34.1/Response/SAT/Whole.lean) supplies a second route to stationarity. [The exponential inequality](lean/lean-4.34.1/Response/SAT/Priced.lean), [discrete shape estimate](lean/lean-4.34.1/Response/SAT/Four.lean) and [reveal comparison](lean/lean-4.34.1/Response/SAT/Reveal.lean) reduce the full-end sign to three marked costs and the endpoint score. [Both channel endpoints](lean/lean-4.34.1/Response/SAT/FixedEnd.lean) are stationary under the prior hypotheses. The blind score is zero and [the revealing score equals the scalar trial](lean/lean-4.34.1/Response/SAT/AtZero.lean). [One row test](papers/sat3/attachments/sign/BARRIER.md) replaces the spectral step for the moving endpoint. [The marked costs](lean/lean-4.34.1/Response/SAT/MarkCost.lean) now have a direct Green integral formula.

[The thirteen full-end rows](papers/sat3/attachments/estimates/GEOMETRIC-ROWS.md) are checked by the kernel and [extended to all indices](lean/lean-4.34.1/Response/SAT/GRows.lean) given the scalar and proxy inputs. [The two revealing-background costs](lean/lean-4.34.1/Response/SAT/GFull.lean) follow for all calibrated targets under the scalar, shape and proxy conditions. [Column substitution and symmetry](lean/lean-4.34.1/Response/SAT/GMoving.lean), [integrated comparison](lean/lean-4.34.1/Response/SAT/GSampled.lean) and [the exact reference cost](lean/lean-4.34.1/Response/SAT/GRTotal.lean) are proved.

[The actual moving charge](lean/lean-4.34.1/Response/SAT/GRealPrice.lean) is identified and reduced to [one scalar row inequality](lean/lean-4.34.1/Response/SAT/GAverage.lean), using the explicit five fractions and verified polynomial comparison. [The excess of one arm](lean/lean-4.34.1/Response/SAT/GArmSplit.lean) splits by moment uniqueness. [The calibrated moving-price branch with $\kappa\le0.74$](lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) now has certified two-arm prices, including the continuous step; this does not by itself settle the full stationary sign comparison.

[Strict sides](lean/lean-4.34.1/Response/SATModel/Strict.lean) gives the upper direction from a zero trial at the stationary law and the lower direction given vanishing energy at the boundary. [Model](lean/lean-4.34.1/Response/SATModel.lean), [graph](lean/lean-4.34.1/Response/SATGraph.lean) and [sign](lean/lean-4.34.1/Response/SATSign.lean) include the fixed-count clock, strict dilution and transfer to proper clauses given zero energy, finite pairing lemmas and selected numerical subcalculations. Both the original and [integer replays](papers/sat3/attachments/replay.py) are external to Lean.

**Random 3-SAT: moving-row prices.** [Lean proves the two-arm pricing reduction](lean/lean-4.34.1/Response/SAT/GTwoArms.lean): given deterministic `ArmRows`, the tested four-moment inputs, the coefficient caps and the scalar inverse cap of 5, it yields `Reflection.Prices`. This includes the flat small-parameter branch and the grouped-arm integrals. [The scalar-box bridge](lean/lean-4.34.1/Response/SAT/GBox.lean) then derives all 400 denominator caps, the four coarse moments and the inverse cap from the existing scalar box and fixed-point identity. [The chosen-prior specialization](lean/lean-4.34.1/Response/SAT/GTailCap.lean) checks the small-$D$ range $D\le 0.01$ by an integer certificate and controls the extra-arm mass for calibrated disclosures with $\kappa\le0.74$. It leaves only `Green.Tested` and `MovingGrid` on the fixed scalar prior for this moving-price step; the latter tests $0.01<D\le1$.

[The Möbius Gram isometry](lean/lean-4.34.1/Response/SAT/GIsometry.lean) exactly preserves the centered log-kernel distance and proves a comparison for powers of affine tests in the transformed coordinate. [The 13 reference rows](lean/lean-4.34.1/Response/SAT/GSurplus.lean) are now checked by rational upper rounding and an integer certificate, including the revised additive allowance $0.0000071\cdot 3.9(i+1)$. [The reference-side bridge](lean/lean-4.34.1/Response/SAT/GReference.lean) now also proves the substitution from the actual selected prior using the centered Gram isometry and discharges `Green.Tested`; the reference pair and single bounds have no remaining numerical input. `priced_selected` assumes `MovingGrid`; [the integrated proof](lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) now supplies it for the selected stationary prior and proves `verified_prices` for calibrated disclosures with $\kappa\le0.74$.

[The 11-point proxy comparison](lean/lean-4.34.1/Response/SAT/GMini.lean) verifies its distance from the existing 84-atom arm. [Directed Horner evaluation](lean/lean-4.34.1/Response/SAT/GHorner.lean) bounds the endpoint polynomial and certifies a lower bound for the continuous right-hand side throughout each cell using the same square-root weights as the left-hand side. [All 73 finite margins and their continuous right-side assembly](lean/lean-4.34.1/Response/SAT/GMargin.lean) are checked against the rational grid values.

[The exact signed expansion](lean/lean-4.34.1/Response/SAT/GMenu.lean) identifies the analytic prices and the 11-atom integrals with their rational expressions. [The diagonal certificate](lean/lean-4.34.1/Response/SAT/GDiagonal.lean) proves all 275 index checks in the kernel. [GCertifiedGrid](lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) connects both continuous sides; this closes the price test on the stated branch, not the remaining sign and threshold arguments.

**Random 3-SAT: upper-side provenance.** [Achlioptas–Vorobyev v2, Theorems 1–2 and Table 1](https://arxiv.org/html/2611.40512v2#S2) give the written finite-model upper bound and the bracket `(4.2667842939638, 4.2667842940245)` for the selected survey-propagation zero. The authors’ [ancillary Lean README](https://arxiv.org/src/2611.40512v2/anc/lean/LEAN-README.txt) lists a separate formal bracket `(4.2667842934, 4.26678429403)` for the tree zero and assigns the finite-model interpolation conclusion to the written paper. In this branch, [`verified_zero`, `verified_unique` and `verified_upper`](lean/lean-4.34.1/Response/SATModel/Certified.lean) check the narrower bracket, uniqueness in the stated domain, and the exponential bound on the probability of a nearly satisfying assignment at every fixed density strictly above the selected zero for all three clause-sampling models. See the [pinned axiom receipt](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7675366479) for this earlier upper-side check. The combined endpoint above also derives the zero-energy premise of the lower transfer.

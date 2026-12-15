# Random 3-SAT verification

[Paper](../sat3.pdf) · [Lean replay](../../../lean/lean-4.34.1/proofs/sat3/README.md) · [Numerical replay](CHECKS.md) · [All projects](../../../VERIFICATION.md)

[Threshold theorem](#original-model-endpoint) · [Clean build](#clean-release-build) · [Proof components](#selected-proof-components) · [Moving-row prices](#moving-row-prices) · [Earlier upper bound](#upper-bound-and-provenance)

## Original-model endpoint

Lean verified `Response.SATModel.Boundary.strict_threshold_actual` end to end ([research receipt, private provenance](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7723055767)). For any integer clause-count sequence with `m(n) / n` tending to a nonnegative density, the probability of satisfiability tends to one strictly below the selected zero and to zero strictly above it. It covers clauses on three distinct variables, sampled with or without replacement of signed clauses (identifying permutations), as well as the auxiliary independent-literal-slot model.

The zero lies in the open interval `(4.2667842939638, 4.2667842940245)`. The theorem does not make a claim at equality. The separate floor and counting statements and the two explicit proper-model specializations are also checked.

The strict Lean 4.34.1 check used `warningAsError` and `autoImplicit=false` with previously verified dependency objects. All nine printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The dependency closure includes proofs of the graph realization and stationary sign bound.

This export includes the [actual threshold module](../../../lean/lean-4.34.1/proofs/sat3/SATReverseThresholdActual.lean), the [independent acceptance statements](../../../lean/lean-4.34.1/proofs/sat3/SATReleaseModelAudit.lean) and the [offline source preparation and replay](../../../lean/lean-4.34.1/proofs/sat3/README.md) for the 2,745-module closure.

## Clean release build

The [Windows replay receipt](../../../lean/lean-4.34.1/proofs/sat3/checks/windows-2026-12-15/README.md) records 2,745 successful project-module builds from an empty object directory, with Lean 4.34.1 and the pinned Mathlib. Nine axiom probes passed, with only `propext`, `Classical.choice` and `Quot.sound`. The release includes the replay fixes and the exact source closure from the validated revision.

## Selected proof components

[The numerical checks](CHECKS.md) include the 13 reference programs, two input tables and the comparison of six moment tables. [The proof sources](SOURCE-INDEX.md) give the corresponding mathematical argument. The following sections describe the Lean proofs. The numerical programs run separately.

### Transfer to the original model

[Strict sides](../../../lean/lean-4.34.1/Response/SATModel/Strict.lean) gives the upper direction from a zero trial at the stationary law and the lower direction given vanishing energy at the boundary. [Model](../../../lean/lean-4.34.1/Response/SATModel.lean), [graph](../../../lean/lean-4.34.1/Response/SATGraph.lean) and [sign](../../../lean/lean-4.34.1/Response/SATSign.lean) include the fixed-count clock, strict dilution and transfer to proper clauses given zero energy, finite pairing lemmas and selected numerical subcalculations. Both the original and [integer replays](replay.py) are external to Lean.

### Calibration and stationarity

[The Poisson update](../../../lean/lean-4.34.1/Response/SAT/Positive.lean) preserves calibration at a regular stationary scalar law. [The marked-slot calculation](../../../lean/lean-4.34.1/Response/SAT/Inserted.lean) handles zero weights. [Gram](../../../lean/lean-4.34.1/Response/SAT/Gram.lean) derives the positive series from the clause entropy. [Stationarity](../../../lean/lean-4.34.1/Response/SAT/Optimize.lean) is proved from the full functional for a regular nontrivial stationary prior, including the [Poisson derivative](../../../lean/lean-4.34.1/Response/SAT/Path.lean), the [clause derivative](../../../lean/lean-4.34.1/Response/SAT/Cubic.lean) and [continuity](../../../lean/lean-4.34.1/Response/SAT/Cont.lean). [Reflection](sign/REFLECTION.md) gives a shorter comparison.

The [finite kernel](../../../lean/lean-4.34.1/Response/SAT/Cross.lean), [independent averaging](../../../lean/lean-4.34.1/Response/SAT/Family.lean), [two Poisson derivatives](../../../lean/lean-4.34.1/Response/SAT/Insert.lean), [cancellation by calibration](../../../lean/lean-4.34.1/Response/SAT/Remove.lean), [score comparison between stationary channels](../../../lean/lean-4.34.1/Response/SAT/Scores.lean), [two-direction correction given scalar and endpoint estimates](../../../lean/lean-4.34.1/Response/SAT/Improved.lean) and [two-stage null replacement for finite mixtures](../../../lean/lean-4.34.1/Response/SAT/Compare.lean) are proved.

### Endpoint scores and marked costs

[Whole-step ascent](../../../lean/lean-4.34.1/Response/SAT/Whole.lean) supplies a second route to stationarity. [The exponential inequality](../../../lean/lean-4.34.1/Response/SAT/Priced.lean), [discrete shape estimate](../../../lean/lean-4.34.1/Response/SAT/Four.lean) and [reveal comparison](../../../lean/lean-4.34.1/Response/SAT/Reveal.lean) reduce the full-end sign to three marked costs and the endpoint score.

[Both channel endpoints](../../../lean/lean-4.34.1/Response/SAT/FixedEnd.lean) are stationary under the prior hypotheses. The blind score is zero and [the revealing score equals the scalar trial](../../../lean/lean-4.34.1/Response/SAT/AtZero.lean). [One row test](sign/BARRIER.md) replaces the spectral step for the moving endpoint. [The marked costs](../../../lean/lean-4.34.1/Response/SAT/MarkCost.lean) have a direct Green integral formula.

[The thirteen full-end rows](estimates/GEOMETRIC-ROWS.md) are checked by the kernel and [extended to all indices](../../../lean/lean-4.34.1/Response/SAT/GRows.lean) given the scalar and proxy inputs. [The two revealing-background costs](../../../lean/lean-4.34.1/Response/SAT/GFull.lean) follow for all calibrated targets under the scalar, shape and proxy conditions. [Column substitution and symmetry](../../../lean/lean-4.34.1/Response/SAT/GMoving.lean), [integrated comparison](../../../lean/lean-4.34.1/Response/SAT/GSampled.lean) and [the exact reference cost](../../../lean/lean-4.34.1/Response/SAT/GRTotal.lean) are proved.

[The actual moving charge](../../../lean/lean-4.34.1/Response/SAT/GRealPrice.lean) is identified and reduced to [one scalar row inequality](../../../lean/lean-4.34.1/Response/SAT/GAverage.lean), using the explicit five fractions and verified polynomial comparison. [The excess of one arm](../../../lean/lean-4.34.1/Response/SAT/GArmSplit.lean) splits by moment uniqueness. [The calibrated moving-price branch with $\kappa\le0.74$](../../../lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) has certified two-arm prices, including the continuous step. The full stationary sign comparison requires additional arguments.

### Moving-row prices

The [two-arm pricing reduction](../../../lean/lean-4.34.1/Response/SAT/GTwoArms.lean) takes deterministic `ArmRows`, the tested four-moment inputs, the coefficient caps and the scalar inverse cap of 5 as inputs and yields `Reflection.Prices`. This includes the flat small-parameter branch and the grouped-arm integrals.

[The scalar-box bridge](../../../lean/lean-4.34.1/Response/SAT/GBox.lean) then derives all 400 denominator caps, the four coarse moments and the inverse cap from the existing scalar box and fixed-point identity. [The chosen-prior specialization](../../../lean/lean-4.34.1/Response/SAT/GTailCap.lean) checks the small-$D$ range $D\le 0.01$ by an integer certificate and controls the extra-arm mass for calibrated disclosures with $\kappa\le0.74$. It leaves only `Green.Tested` and `MovingGrid` on the fixed scalar prior for this moving-price step. The latter tests $0.01<D\le1$.

[The Möbius Gram isometry](../../../lean/lean-4.34.1/Response/SAT/GIsometry.lean) exactly preserves the centered log-kernel distance and proves a comparison for powers of affine tests in the transformed coordinate. [The 13 reference rows](../../../lean/lean-4.34.1/Response/SAT/GSurplus.lean) are checked by rational upper rounding and an integer certificate, including the revised additive allowance $0.0000071\cdot 3.9(i+1)$.

[The reference-side bridge](../../../lean/lean-4.34.1/Response/SAT/GReference.lean) also proves the substitution from the actual selected prior using the centered Gram isometry and discharges `Green.Tested`. The reference pair and single bounds have no remaining numerical input.

`priced_selected` assumes `MovingGrid`. [The integrated proof](../../../lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) supplies it for the selected stationary prior and proves `verified_prices` for calibrated disclosures with $\kappa\le0.74$.

### Grid certificates

[The 11-point proxy comparison](../../../lean/lean-4.34.1/Response/SAT/GMini.lean) verifies its distance from the existing 84-atom arm. [Directed Horner evaluation](../../../lean/lean-4.34.1/Response/SAT/GHorner.lean) bounds the endpoint polynomial and certifies a lower bound for the continuous right-hand side throughout each cell using the same square-root weights as the left-hand side. [All 73 finite margins and their continuous right-side assembly](../../../lean/lean-4.34.1/Response/SAT/GMargin.lean) are checked against the rational grid values.

[The exact signed expansion](../../../lean/lean-4.34.1/Response/SAT/GMenu.lean) identifies the analytic prices and the 11-atom integrals with their rational expressions. [The diagonal certificate](../../../lean/lean-4.34.1/Response/SAT/GDiagonal.lean) proves all 275 index checks in the kernel. [GCertifiedGrid](../../../lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) connects both continuous sides and closes the price test on the stated branch. The sign and threshold arguments use additional results.

## Upper bound and provenance

[Achlioptas–Vorobyev v2, Theorem 2, Proposition 3, Table 1 and Corollary 5](https://arxiv.org/html/2611.40512v2#S2) give the written finite-model upper bound and the bracket `(4.2667842939638, 4.2667842940245)` for the selected survey-propagation zero. The authors’ [ancillary Lean README](https://arxiv.org/src/2611.40512v2/anc/lean/LEAN-README.txt) lists a separate formal bracket `(4.2667842934, 4.26678429403)` for the tree zero and assigns the finite-model interpolation conclusion to the written paper.

In this repository, [`verified_zero`, `verified_unique` and `verified_upper`](../../../lean/lean-4.34.1/Response/SATModel/Certified.lean) check the narrower bracket, uniqueness in the stated domain, and the exponential bound on the probability of a nearly satisfying assignment at every fixed density strictly above the selected zero for all three clause-sampling models. See the [pinned axiom receipt, private provenance](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7675366479) for this earlier upper-side check. The combined endpoint above also derives the zero-energy premise of the lower transfer.

See the [source index](SOURCE-INDEX.md) for the comparison with the full threshold result of Achlioptas and Vorobyev.

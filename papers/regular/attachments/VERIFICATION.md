# Verification and proof dependencies

## Claim being evaluated

For every sufficiently large **fixed** integer $d$, the chromatic number of a uniform simple $d$-regular graph on $n$ labelled vertices equals the integer given in [the main theorem (5)](../regular.pdf#page=4) with probability tending to one, through **all** $n$ with $dn$ even. The stronger [statement (4)](../regular.pdf#page=4) is a classification for every sufficiently large fixed $k$ and every fixed integer $d\ge3$. No effective starting value or joint growth regime is asserted. The full Lean theorem passed at a pinned research commit. The release now includes the proof closure and its [replay instructions](../../../lean/lean-4.34.1/proofs/regular/REPLAY.md); an independent clean build of the export is pending.

## Full original-model research theorem

[The fixed endpoint](../../../lean/lean-4.34.1/proofs/regular/DotRegularActualFinal.lean) proves `regular_sides_actual` and `regular_chromatic_actual` without external estimates. It verifies positive colourability at both adjacent lower anchors, then uses the two-degree transfer to reach all lower fixed degrees. The final declarations were checked strictly in Lean 4.34.1 with only the three standard axioms. [Verification receipt](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7705385915). The result does not certify the reference program or a regime with degree growing with the number of vertices. The research receipt is distinct from the independent clean export replay, which is still pending.

## Separate research positive boundary

At research revision `c8b8435fa`, `Response.Regular.PairingLimit.Planted.positive_boundary` is a Lean theorem for the **original uniform simple labelled regular graph**: for all sufficiently large fixed $k$, at the integer locator $d=a(k)$ with $d\ge3$ and positive sign, the colourability probability tends to one along the admissible orders $dn$ even. The sign test is the strict inequality $q^d<Z_d^2$ at the fixed point, in the notation of the manuscript. There is no external moment hypothesis. The pin follows a direct pairing and pruning route, so it does not wait for the independent short-cycle proof route below.

The [clean research replay record](https://github.com/ChanTinPing/sun-prize-research/blob/63b844f83db0b1856c26e74853e7f8315045445c/research/release-lean/README.md#L74-L88) reports 839 project modules and 5,307 transitively audited declarations, accepting only the three standard axioms. The optional warning allowance applies only to unchanged upstream release files, not to the new proof. See [the positive endpoint source](https://github.com/ChanTinPing/sun-prize-research/blob/c8b8435fa46b4c45ec190a3b3ebf544395f6d2fb/research/release-lean/regular/RegularPositive.lean) and [the scoped research handoff](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7701674145). These are research provenance; the complete theorem and replay instructions for this release are linked above.

The same positive-boundary source's `regular_sides` and `chromatic_number` take `OuterEstimates` as input. Separate research modules now supply two of those cases on the original simple model.

## Separate research negative boundary and upper exterior

At research revision [`1f27b928`](https://github.com/ChanTinPing/sun-prize-research/commit/1f27b928ae01f706ec2057ec83f66f0af64ccc29), `Response.Regular.DotOuter.negative_locator_direct` proves the limiting noncolourability conclusion at the integer locator when the specified warning fixed point has negative rate. At the same revision, `regular_high_exterior` proves noncolourability for every sufficiently large fixed $k$ and each fixed $d$ satisfying $(2k-1)\log k-d\le 11/20$. For large $k$ the locator bounds in the manuscript put every $d>a(k)$ in this range. Both conclusions use uniform simple labelled graphs with $dn$ even. The [strict module and axiom record](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7703090547) reports only the three standard axioms; this increment has not had a separate clean replay.

The paper credits CEH for its outside bounds and ACG for its negative test. The new Lean modules prove the two noncolourability cases by a direct route; they do not claim a formalization of those published general results. The lower exterior and the final combination were closed by the full research endpoint above. The [release closure](../../../lean/lean-4.34.1/proofs/regular/REPLAY.md) includes the modules used by the final theorem.

### Why the lower-exterior transfer uses two degrees

Removing a spanning 2-regular subgraph (a disjoint union of cycles through all vertices) lowers every degree by exactly two. Thus two adjacent anchor degrees cover both parities. The converse sampling operation is not uniform: a high-degree graph obtained by choosing two disjoint colour classes of edges can occur once for each spanning 2-factor it contains. For example, the triangular prism has four such factors, while $K_{3,3}$ has six; in either cubic graph these count the perfect matchings left after removal. This bias is why the proof bounds the second moment of the number of factors, rather than treating the union as uniform.

The stronger contiguity statement is classical; see [Robalewska, *2-factors in random regular graphs*](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291097-0118%28199611%2923%3A3%3C215%3A%3AAID-JGT1%3E3.0.CO%3B2-V) and the explicit disjoint-union formulation in [Wormald, Theorem 4.15(iv)](https://users.monash.edu.au/~nwormald/papers/regsurveyfull.pdf#page=42). This is background, not an extra axiom in the Lean proof.


## Reproduction

The module [Response.Regular](../../../lean/lean-4.34.1/Response/Regular.lean) imports the regular-graph development. Build with `lake build Response.Regular` using the toolchain and dependency revision in the project root. The files were checked individually in dependency order with Lean 4.34.1 against the declared Mathlib revision. At revision `e5f941a3df4553253a7f3a89e911dfc26fccf283` the 689 regular-graph files, including the audit, matched the compiled inputs byte for byte. To repeat the audit after building, run `lake env lean Response/Regular/Audit.lean` using the [audit file](../../../lean/lean-4.34.1/Response/Regular/Audit.lean). The dependency check `#print axioms` on each declaration below reported only the standard Lean foundations `propext`, `Classical.choice`, `Quot.sound`. This check says nothing about conclusions outside the declarations' hypotheses.

| Declaration in `Response.Regular` | Scope |
|---|---|
| [strict_sign](../../../lean/lean-4.34.1/Response/Regular/Occupancy.lean) | Strict comparison at every cross-multiplied fixed point with nonzero hard mass for $k,d\ge3$, using the probability recurrence |
| [locator_step](../../../lean/lean-4.34.1/Response/Regular/Locator.lean) | Strict increase of the locator from $k=3$, hence existence of the first crossing |
| [warning_ratio](../../../lean/lean-4.34.1/Response/Regular/WarningRatio.lean) | Histogram probability ratio for arbitrary finite families of assignments with the stated reversal law |
| [colorable](../../../lean/lean-4.34.1/Response/Regular/Forest.lean) | Every valid assignment with acyclic residual graph yields an actual proper colouring |
| [identical_lists](../../../lean/lean-4.34.1/Response/Regular/Support.lean) | Two forest assignments admitting one common selection have equal lists |
| [excess_le](../../../lean/lean-4.34.1/Response/Regular/Excess.lean) | Upper bound on excess row mass using only hard coordinates and finite entropy caps |
| [gauge_mass](../../../lean/lean-4.34.1/Response/Regular/Gauge.lean) | Weighted gain of $t/6$ in squared Hellinger distance before modifying rare rows |
| [directional_bound](../../../lean/lean-4.34.1/Response/Regular/Reversal.lean) | Conditional entropy inequality with explicit reversal defect and normalizer |
| [pin_tail](../../../lean/lean-4.34.1/Response/Regular/PinTail.lean) | Large-set sum in (22) for arbitrary paired projections and independent draws |
| [simple_conditioning](../../../lean/lean-4.34.1/Response/Regular/Conditioning.lean) | Finite-box small-subgraph conditioning from two families of point-mass limits and the second-moment upper bound |
| [regular_lower](../../../lean/lean-4.34.1/Response/Regular/Lower.lean) | The preceding implication for a sound count on the actual uniform regular graph space |
| [onePoint_of_sides](../../../lean/lean-4.34.1/Response/Regular.lean) | Exact passage from (4) to (5) with the parity restriction |
| [regular_lower_of_factorials](../../../lean/lean-4.34.1/Response/Regular/Factorial.lean) | Point probabilities from mixed factorial moments, then the preceding lower implication |
| [schur_factor](../../../lean/lean-4.34.1/Response/Regular/Schur.lean) | General determinant identity with invertible difference block and compressed edge covariance |
| [reversal_margin](../../../lean/lean-4.34.1/Response/Regular/Positive.lean) | Strict Gaussian margin along the nonsingular warning covariance path |
| [lattice_tail](../../../lean/lean-4.34.1/Response/Regular/Lattice.lean) | Uniform upper bound on Gaussian sums on translated lattices in arbitrary finite rank |
| [density_cost](../../../lean/lean-4.34.1/Response/Regular/Sparse.lean) | Pointwise density control even for a rare double wildcard |
| [centre_transfer](../../../lean/lean-4.34.1/Response/Regular/Transfer.lean) | Entropy comparison for sparse changes with bounded weighted second moments |
| [pin_probability](../../../lean/lean-4.34.1/Response/Regular/Sockets.lean) | Uniform socket probability for arbitrary disjoint prescriptions |
| [cycle_limit](../../../lean/lean-4.34.1/Response/Regular/CycleScale.lean) | Explicit simple-cycle scale limit for each fixed length |
| [overlap_limit](../../../lean/lean-4.34.1/Response/Regular/CycleScale.lean) | Vanishing of the scale for more prescribed edges than vertices |
| [graph_conditioned](../../../lean/lean-4.34.1/Response/Regular/Uniform.lean) | Conditioned socket law equals the uniform simple regular graph law for every statistic |
| [trace_series](../../../lean/lean-4.34.1/Response/Regular/Trace.lean) | Paired logarithm series for the real nonconstant spectrum |
| [simple_ratio](../../../lean/lean-4.34.1/Response/Regular/Trace.lean) | Residual-cycle and simplicity corrections in the second-moment ratio |
| [path_dets](../../../lean/lean-4.34.1/Response/Regular/Operator.lean) | Positivity of both determinants along the triangular-operator interpolation |
| [from_operator](../../../lean/lean-4.34.1/Response/Regular/Operator.lean) | Combined conditional result using real triangular matrices and mixed factorial moments |
| [normalized_perturbation](../../../lean/lean-4.34.1/Response/Regular/Perturbation.lean) | Tilt and grouping error with no inverse power of the tilted mass |
| [joint_bound](../../../lean/lean-4.34.1/Response/Regular/Marginal.lean) | Squared norm of the raw joint perturbation |
| [marginal_bound](../../../lean/lean-4.34.1/Response/Regular/Marginal.lean) | Dimension-independent control for the signed marginal |
| [mass_bound](../../../lean/lean-4.34.1/Response/Regular/Marginal.lean) | Dimension-independent row mass error by two signed cancellations |
| [product_perturbation](../../../lean/lean-4.34.1/Response/Regular/ProductBase.lean) | Comparison of grouped normalized rows with a product base under explicit caps |
| [rare_number](../../../lean/lean-4.34.1/Response/Regular/Rare.lean) | Number of exceptional rows in terms of port divergence |
| [rare_logs](../../../lean/lean-4.34.1/Response/Regular/Rare.lean) | Combined normalization and log-error bound after replacement |
| [finite_directional](../../../lean/lean-4.34.1/Response/Regular/FiniteDirectional.lean) | Full finite directional estimate up to the conditional star normalizers |
| [replace_one](../../../lean/lean-4.34.1/Response/Regular/Preimage.lean) | Preimage estimate using one marginal and the planted wildcard slice |
| [replace_both](../../../lean/lean-4.34.1/Response/Regular/Preimage.lean) | Double wildcard estimate |
| [four_moments](../../../lean/lean-4.34.1/Response/Regular/Preimage.lean) | Weighted second moment for the four derivative or pin contributions |
| [star_sum](../../../lean/lean-4.34.1/Response/Regular/StarSum.lean) | Finite summation of the centred derivative and quadratic remainders with irregular charges |
| [root_transfer](../../../lean/lean-4.34.1/Response/Regular/RootTransfer.lean) | Scalar entropy comparison with no lower bound on intermediate mass |
| [planted_cap](../../../lean/lean-4.34.1/Response/Regular/EdgeEntropy.lean) | Log cap from the minimum positive reference mass |
| [edge_entropy](../../../lean/lean-4.34.1/Response/Regular/EdgeEntropy.lean) | Edge entropy with no exceptional-row tail, including forbidden pairs |
| [port_divergence](../../../lean/lean-4.34.1/Response/Regular/PortDivergence.lean) | Absorption from weighted second moments and the planted edge cap |
| [absorb_low](../../../lean/lean-4.34.1/Response/Regular/Absorb.lean) | Sufficient finite thresholds for strict negativity away from the product case |
| [low_unique](../../../lean/lean-4.34.1/Response/Regular/LowUnique.lean) | Uniqueness under explicit port, mass, star, test and numerical hypotheses |
| [move_support](../../../lean/lean-4.34.1/Response/Regular/Move.lean) | A masked output displacement has at most four coordinates |
| [move_bound](../../../lean/lean-4.34.1/Response/Regular/Move.lean) | Deterministic near and far bounds for a masked displacement |
| [singleton_moment](../../../lean/lean-4.34.1/Response/Regular/Singleton.lean) | Weighted second moment of every displacement coordinate |
| [singleton_sparse](../../../lean/lean-4.34.1/Response/Regular/Singleton.lean) | Warning II (5) from first and second factorial moments and centre caps |
| [single_sites](../../../lean/lean-4.34.1/Response/Regular/Sites.lean) | Product-law bound for an arbitrary set of singleton positions |
| [site_moments](../../../lean/lean-4.34.1/Response/Regular/SiteMoments.lean) | First and second factorial moments of singleton marks |
| [hard_moments](../../../lean/lean-4.34.1/Response/Regular/HardMoments.lean) | Planted star moment bounds using hard-centre avoidance |
| [Z_bounds](../../../lean/lean-4.34.1/Response/Regular/Bonferroni.lean) | First two powers for the probability of missing at least one colour |
| [Y_bounds](../../../lean/lean-4.34.1/Response/Regular/Bonferroni.lean) | Two-colour and three-colour powers for missing at least two colours |
| [root_bracket](../../../lean/lean-4.34.1/Response/Regular/Bracket.lean) | Existence of a fixed point from finite endpoint inequalities |
| [second_replace](../../../lean/lean-4.34.1/Response/Regular/Replace.lean) | Common-prefix expansion of an arbitrary finite product |
| [conditional_replace](../../../lean/lean-4.34.1/Response/Regular/ConditionalReplace.lean) | Exact conditional expansion for arbitrary signed increments |
| [relative_increment](../../../lean/lean-4.34.1/Response/Regular/ConditionalReplace.lean) | Row cancellation for normalized ratios under support inclusion |
| [replacement_log](../../../lean/lean-4.34.1/Response/Regular/ConditionalReplace.lean) | Averaged first-order cancellation and a one-sided pair-remainder estimate |
| [lipschitz_Y](../../../lean/lean-4.34.1/Response/Regular/Speed.lean) | Finite difference bound on the second missing-colour probability |
| [fixed_strict](../../../lean/lean-4.34.1/Response/Regular/Speed.lean) | Strict decrease of the root residual under a power inequality |
| [unique_bracket](../../../lean/lean-4.34.1/Response/Regular/Speed.lean) | Finite existence, uniqueness and positive denominator |
| [avoid_limit](../../../lean/lean-4.34.1/Response/Regular/Decay.lean) | Scaled avoidance probability throughout a sublinear window |
| [scaled_terms](../../../lean/lean-4.34.1/Response/Regular/Endpoint.lean) | Three scaled binomial terms at each bracket endpoint |
| [scaled_speed](../../../lean/lean-4.34.1/Response/Regular/Endpoint.lean) | Vanishing rescaled bound on the change of the second missing-colour probability |
| [eventual_unique](../../../lean/lean-4.34.1/Response/Regular/Critical.lean) | Existence and uniqueness along all families in the sublinear window |
| [window_unique](../../../lean/lean-4.34.1/Response/Regular/Critical.lean) | Uniform existence and uniqueness over all integers in a logarithmic window |
| [window_sign](../../../lean/lean-4.34.1/Response/Regular/Window.lean) | Uniform fixed point with positive denominator and strict sign, using the probability recurrence |
| [Z_third](../../../lean/lean-4.34.1/Response/Regular/Band.lean) | Third-order upper bound for one missing colour |
| [moving_terms](../../../lean/lean-4.34.1/Response/Regular/Moving.lean) | Three scaled terms with a moving probability |
| [scaled_Z](../../../lean/lean-4.34.1/Response/Regular/Moving.lean) | Scaled validity probability |
| [wildcard_limit](../../../lean/lean-4.34.1/Response/Regular/Moving.lean) | Wildcard probability at a moving fixed point |
| [logarithmic_loss](../../../lean/lean-4.34.1/Response/Regular/Loss.lean) | Scaled logarithmic loss from the first moment |
| [edge_correction](../../../lean/lean-4.34.1/Response/Regular/Loss.lean) | Cubic bound on the edge log correction |
| [rate_shift](../../../lean/lean-4.34.1/Response/Regular/Rate.lean) | Difference between the warning and ordinary annealed rates |
| [rate_expansion](../../../lean/lean-4.34.1/Response/Regular/Expansion.lean) | Leading expansion throughout a sublinear window |
| [power_error](../../../lean/lean-4.34.1/Response/Regular/PowerError.lean) | Explicit error on the first three scaled avoidance probabilities |
| [loss_error](../../../lean/lean-4.34.1/Response/Regular/LossError.lean) | Finite bound on the logarithmic loss |
| [quantitative_rate](../../../lean/lean-4.34.1/Response/Regular/Quantitative.lean) | Explicit error at finite parameters |
| [uniform_rate](../../../lean/lean-4.34.1/Response/Regular/Quantitative.lean) | Explicit eventually uniform warning-rate estimate in (6) |
| [ratio_inverse](../../../lean/lean-4.34.1/Response/Regular/RatioSeries.lean) | Explicit reciprocal bound for the locator denominator |
| [locator_interval](../../../lean/lean-4.34.1/Response/Regular/LocatorBound.lean) | Rounding error interval with arbitrary fixed slack |
| [boundary_certificate](../../../lean/lean-4.34.1/Response/Regular/Boundary.lean) | Separation of nonboundary degrees and the actual boundary root |
| [rate_sign](../../../lean/lean-4.34.1/Response/Regular/Boundary.lean) | Equivalence of the power and rate comparisons at the root |
| [sides_from_estimates](../../../lean/lean-4.34.1/Response/Regular/ModelInputs.lean) | Conditional (4) from external comparison and operator/moment data |
| [onePoint_of_estimates](../../../lean/lean-4.34.1/Response/Regular.lean) | Conditional (5) with the explicit locator and fixed-point sign |
| [iid_Z](../../../lean/lean-4.34.1/Response/Regular/Words.lean) | Product-word mass of the validity event |
| [iid_Y](../../../lean/lean-4.34.1/Response/Regular/Words.lean) | Product-word mass of the soft event |
| [output_mass](../../../lean/lean-4.34.1/Response/Regular/Letter.lean) | Fixed-point law for the other inputs |
| [head_reversal](../../../lean/lean-4.34.1/Response/Regular/HeadTable.lean) | Port symmetry under reversal |
| [port_marginal](../../../lean/lean-4.34.1/Response/Regular/HeadTable.lean) | One-replica output law |
| [port_factor](../../../lean/lean-4.34.1/Response/Regular/HeadTable.lean) | Compatibility kernel factorization |
| [tensor_unit](../../../lean/lean-4.34.1/Response/Regular/Planted.lean) | Normalization of the product kernel |
| [planted_excess](../../../lean/lean-4.34.1/Response/Regular/Planted.lean) | Hard-block inequality with the planted marginal |
| [selected_site](../../../lean/lean-4.34.1/Response/Regular/StarLaw.lean) | Port table at an arbitrary specified position |
| [star_ports](../../../lean/lean-4.34.1/Response/Regular/StarLaw.lean) | Averaged one-replica port law |
| [product_ports](../../../lean/lean-4.34.1/Response/Regular/ProductStars.lean) | Two independent replicas with the product compatibility kernel |
| [change_only](../../../lean/lean-4.34.1/Response/Regular/Signal.lean) | Deleting one letter can change the signal only at a singleton hard letter |
| [paired_mask](../../../lean/lean-4.34.1/Response/Regular/Changes.lean) | Actual paired signal is a masked centre |
| [star_changes](../../../lean/lean-4.34.1/Response/Regular/Changes.lean) | Factorial moment bounds for changes in the actual planted star |
| [valid_ports](../../../lean/lean-4.34.1/Response/Regular/GoodWord.lean) | Port law on the positive reference support of valid words |
| [displacement_difference](../../../lean/lean-4.34.1/Response/Regular/Displacement.lean) | Identification of the sparse displacement test with the port and centre deviations |
| [independent_coupling](../../../lean/lean-4.34.1/Response/Regular/Coupling.lean) | Product reference has the required marginals |
| [good_moments](../../../lean/lean-4.34.1/Response/Regular/Coupling.lean) | One-star bounds on the valid subtype |
| [coupled_displacement](../../../lean/lean-4.34.1/Response/Regular/CoupledEstimate.lean) | Weighted displacement size on arbitrary couplings of the planted words |
| [table_support](../../../lean/lean-4.34.1/Response/Regular/TableSupport.lean) | Absolute continuity of all port laws under a positive reference |
| [planted_log](../../../lean/lean-4.34.1/Response/Regular/PlantedLog.lean) | Logarithmic cap at allowed ports from a single-cell lower bound |
| [coupled_divergence](../../../lean/lean-4.34.1/Response/Regular/CoupledDivergence.lean) | Port divergence bound on valid stars from explicit scalar and marginal inequalities |
| [moment_limits](../../../lean/lean-4.34.1/Response/Regular/MomentScale.lean) | Normalized conditional factorial moments of the number of singleton input colours |
| [paired_centres](../../../lean/lean-4.34.1/Response/Regular/CentreLaw.lean) | Centre probabilities for the product distribution on actual valid stars |
| [eventually_balanced](../../../lean/lean-4.34.1/Response/Regular/Balance.lean) | Single-replica centre and port asymptotics uniformly through the recurrence bracket |
| [paired_balance](../../../lean/lean-4.34.1/Response/Regular/CellBounds.lean) | Positive cell floor and two-sided ratio control |
| [moment_normalized](../../../lean/lean-4.34.1/Response/Regular/LogScale.lean) | Rescaled moments with logarithmic factors |
| [size_limit](../../../lean/lean-4.34.1/Response/Regular/SizeLimit.lean) | Exact limit $kd^2R\to72$ |
| [absorption_limits](../../../lean/lean-4.34.1/Response/Regular/AbsorptionLimit.lean) | Vanishing coefficient and limiting displacement constant $14376960$ |
| [floor_cap](../../../lean/lean-4.34.1/Response/Regular/AbsorptionLimit.lean) | Logarithmic lower cut-off for allowed cells |
| [derive_comparison](../../../lean/lean-4.34.1/Response/Regular/PortComparison.lean) | Sufficient finite conditions for the first inequality of Warning II (3) |
| [comparison_limit](../../../lean/lean-4.34.1/Response/Regular/ComparisonLimit.lean) | Uniform entropy comparison for any family satisfying the degree asymptotic |
| [uniform_comparison](../../../lean/lean-4.34.1/Response/Regular/ComparisonLimit.lean) | Simultaneous entropy comparison for all solutions in the logarithmic window |
| [word_margins](../../../lean/lean-4.34.1/Response/Regular/WordMargins.lean) | One-coordinate margins from each replica of the coupling |
| [hard_domination](../../../lean/lean-4.34.1/Response/Regular/WordMargins.lean) | Hard port mass at most the associated hard centre mass |
| [energy_abs](../../../lean/lean-4.34.1/Response/Regular/EnergyAbs.lean) | Absolute weighted quadratic energy bounded by the hard block alone |
| [cell_gap](../../../lean/lean-4.34.1/Response/Regular/CellGap.lean) | Logarithmic scalar gap for arbitrary fixed positive cap parameter |
| [hard_square_cost](../../../lean/lean-4.34.1/Response/Regular/SquareCost.lean) | Summed squared deviations of the hard block |
| [square_cost](../../../lean/lean-4.34.1/Response/Regular/SquareCost.lean) | All-cell squared deviations bounded by entropy |
| [hard_excess](../../../lean/lean-4.34.1/Response/Regular/SquareCost.lean) | Absolute excess on the actual planted kernel |
| [derive_squares](../../../lean/lean-4.34.1/Response/Regular/PortSquares.lean) | Finite square and excess bounds for all couplings of actual words |
| [squares_limit](../../../lean/lean-4.34.1/Response/Regular/SquaresLimit.lean) | Uniform bounds along arbitrary degree families |
| [uniform_squares](../../../lean/lean-4.34.1/Response/Regular/SquaresLimit.lean) | Both squared estimates in (3) and sharpened (4) throughout the logarithmic window |
| [used_entry](../../../lean/lean-4.34.1/Response/Regular/Out.lean) | Strict positivity of every empirical table entry visited on positive mass |
| [product_row_cap](../../../lean/lean-4.34.1/Response/Regular/Out.lean) | Row sums of the weighted product kernel at most twice the output mass |
| [product_domination](../../../lean/lean-4.34.1/Response/Regular/Out.lean) | Reversal and the allowed-cell floor give the uniform domination constant four |
| [step_scaled](../../../lean/lean-4.34.1/Response/Regular/StepMass.lean) | Direction-dependent weights including erased and zero rows |
| [step_scaled_sum](../../../lean/lean-4.34.1/Response/Regular/StepNorm.lean) | Positive normalizers and the exact scaling identity |
| [test_pos](../../../lean/lean-4.34.1/Response/Regular/StepNorm.lean) | Strictly positive test on actual positive empirical entries |
| [test_ratio](../../../lean/lean-4.34.1/Response/Regular/StepNorm.lean) | Test-ratio factorization on the support |
| [low_criterion](../../../lean/lean-4.34.1/Response/Regular/LowCriterion.lean) | Generic strictness criterion with a concrete local test and its conditional factor |
| [cutoff_scale](../../../lean/lean-4.34.1/Response/Regular/PenaltyScale.lean) | Compatibility of the $k^{-20}$ cutoff with the reference mass floor |
| [penalty_scale](../../../lean/lean-4.34.1/Response/Regular/PenaltyScale.lean) | Deterministic upper bound for the low-frequency row penalty |
| [scale_ready](../../../lean/lean-4.34.1/Response/Regular/ScaleReady.lean) | Explicit sufficient inequalities for both entropy absorptions |
| [ready_limit](../../../lean/lean-4.34.1/Response/Regular/ScaleReady.lean) | Uniform absorption for $0<\eta\le10^{-6}$ and fixed positive tilt |
| [specialize_local](../../../lean/lean-4.34.1/Response/Regular/LocalCriterion.lean) | Actual word model reduced to the local weighted log estimate |
| [local_limit](../../../lean/lean-4.34.1/Response/Regular/LocalLimit.lean) | Arbitrary degree families with the required asymptotic |
| [uniform_local](../../../lean/lean-4.34.1/Response/Regular/LocalLimit.lean) | Window-uniform reduction of Warning II (1) to the stated local estimate |
| [off_cross](../../../lean/lean-4.34.1/Response/Regular/Compatible.lean) | Union bound on prohibited pairs of coordinates |
| [compatible_output](../../../lean/lean-4.34.1/Response/Regular/Compatible.lean) | Compatible positive output even for a row of zero empirical mass |
| [step_total_pos](../../../lean/lean-4.34.1/Response/Regular/TestNormal.lean) | Strict positivity of every test row normalizer |
| [test_normalized](../../../lean/lean-4.34.1/Response/Regular/TestNormal.lean) | Exact planted conditional row normalization |
| [star_derivative](../../../lean/lean-4.34.1/Response/Regular/FirstCancellation.lean) | Derivative of the conditional finite product at zero |
| [first_cancellation](../../../lean/lean-4.34.1/Response/Regular/FirstCancellation.lean) | First-order identity for any finite port law with normalized rows |
| [port_cancellation](../../../lean/lean-4.34.1/Response/Regular/PortCancellation.lean) | Exact cancellation in the planted word model |
| [star_endpoint](../../../lean/lean-4.34.1/Response/Regular/UniformCancellation.lean) | Endpoint logarithm agrees with the specified local factor |
| [uniform_cancellation](../../../lean/lean-4.34.1/Response/Regular/UniformCancellation.lean) | Window-uniform centering for every test tilt simultaneously |
| [hit_moment](../../../lean/lean-4.34.1/Response/Regular/HitMoment.lean) | One-letter exponential moment under an independent word law |
| [good_hit_moment](../../../lean/lean-4.34.1/Response/Regular/HitMoment.lean) | Exponential moment after conditioning on word validity |
| [change_cap](../../../lean/lean-4.34.1/Response/Regular/HardOrigin.lean) | Injective assignment of changed sites to hard colours |
| [output_many](../../../lean/lean-4.34.1/Response/Regular/HardOrigin.lean) | A deterministic lower bound for the number of unchanged output pairs |
| [hard_origin](../../../lean/lean-4.34.1/Response/Regular/HardOrigin.lean) | Hard output implies identical paired centre |
| [input_hit_cap](../../../lean/lean-4.34.1/Response/Regular/InputHits.lean) | Deterministic truncation of selected hard-row counts |
| [hit_power](../../../lean/lean-4.34.1/Response/Regular/WeightedHits.lean) | Polynomial moment cap in the logarithmic degree band |
| [weighted_hits](../../../lean/lean-4.34.1/Response/Regular/WeightedHits.lean) | Averaging the count estimate on rows of mass at least $k^{-40}$ |
| [input_sum](../../../lean/lean-4.34.1/Response/Regular/HardInput.lean) | Two projections of the restricted empirical input table |
| [hard_input_bound](../../../lean/lean-4.34.1/Response/Regular/HardInput.lean) | Concrete hard-row marginal bound including wildcard letters |
| [port_cell_bound](../../../lean/lean-4.34.1/Response/Regular/PortCell.lean) | Every joint port cell is bounded by $8/k^2$ |
| [uniform_caps](../../../lean/lean-4.34.1/Response/Regular/PortCaps.lean) | Simultaneous bounds for all planted couplings through the degree window |
| [capped_range](../../../lean/lean-4.34.1/Response/Regular/Capped.lean) | Both nonnegative joint caps are respected |
| [capped_cut](../../../lean/lean-4.34.1/Response/Regular/Capped.lean) | Truncation and exact reverse adjustment |
| [capped_product](../../../lean/lean-4.34.1/Response/Regular/Capped.lean) | Opposite joint masses preserve their product, including zero cells |
| [capped_gain](../../../lean/lean-4.34.1/Response/Regular/CappedGain.lean) | A half squared Hellinger gain on complementary soft pairs |
| [soft_cap_distance](../../../lean/lean-4.34.1/Response/Regular/CappedGain.lean) | Contraction of the absolute square-root perturbation |
| [cap_ready](../../../lean/lean-4.34.1/Response/Regular/CappedGauge.lean) | Three scalar sufficient inequalities with unequal endpoint marginals |
| [cappedGauge_bounds](../../../lean/lean-4.34.1/Response/Regular/CappedGauge.lean) | Unified gain and product rule for every pair of label types |
| [cappedGauge_distance](../../../lean/lean-4.34.1/Response/Regular/CappedGauge.lean) | Square-root contraction with constant one in every orientation |
| [capped_correction](../../../lean/lean-4.34.1/Response/Regular/CapCorrection.lean) | Upward adjustment costs at most twice the inverse-cap factor times the Hellinger energy |
| [capped_conditional](../../../lean/lean-4.34.1/Response/Regular/CapCorrection.lean) | Conditional cap and exact product on positive rows |
| [joint_caps](../../../lean/lean-4.34.1/Response/Regular/JointCaps.lean) | Capping conditions for actual planted port tables |
| [uniform_joint_caps](../../../lean/lean-4.34.1/Response/Regular/UniformJointCaps.lean) | Window-uniform verification of every capping condition |
| [replacement_budget](../../../lean/lean-4.34.1/Response/Regular/PairBudget.lean) | Total weighted log normalization and small-row losses controlled by divergence |
| [budget_scale](../../../lean/lean-4.34.1/Response/Regular/BudgetScale.lean) | Exact scaling including absent and forbidden entries |
| [budget_norm_pos](../../../lean/lean-4.34.1/Response/Regular/BudgetReversal.lean) | Positive normalizers for both retained and replaced rows |
| [budget_reversal](../../../lean/lean-4.34.1/Response/Regular/BudgetReversal.lean) | Product reversal after unilateral row replacement |
| [budget_entropy](../../../lean/lean-4.34.1/Response/Regular/BudgetEntropy.lean) | Finite directional entropy inequality for any admissible joint masses |
| [budget_normalized](../../../lean/lean-4.34.1/Response/Regular/BudgetCancel.lean) | Exact row normalization under the planted kernel |
| [budget_cancel](../../../lean/lean-4.34.1/Response/Regular/BudgetCancel.lean) | Weighted first derivative identity for general admissible tests |
| [budget_endpoint](../../../lean/lean-4.34.1/Response/Regular/BudgetCancel.lean) | Test endpoint logarithm equals the conditional factor logarithm |
| [budget_unique](../../../lean/lean-4.34.1/Response/Regular/BudgetUnique.lean) | Abstract uniqueness criterion combining the local bound and both absorptions |
| [tiny_le](../../../lean/lean-4.34.1/Response/Regular/CappedTable.lean) | The actual replacement threshold lies below the penalty allowance |
| [capped_budget](../../../lean/lean-4.34.1/Response/Regular/CappedTable.lean) | Capped joint table satisfies all three required comparisons |
| [specialize_capped](../../../lean/lean-4.34.1/Response/Regular/CappedCriterion.lean) | Finite implication with the exact capped test of revised Warning II |
| [uniform_capped](../../../lean/lean-4.34.1/Response/Regular/CappedLimit.lean) | Normalized rows, endpoint identity, derivative cancellation and conditional strictness simultaneously throughout the degree window |
| [centre_below_port](../../../lean/lean-4.34.1/Response/Regular/WeightedRows.lean) | Every empirical centre mass is at most twice the associated output mass |
| [weighted_reference](../../../lean/lean-4.34.1/Response/Regular/WeightedRows.lean) | Reference and empirical weighted sums via a direct Hellinger comparison |
| [energy_rows](../../../lean/lean-4.34.1/Response/Regular/RowError.lean) | Weighted row errors sum to the full joint Hellinger energy |
| [row_error_bound](../../../lean/lean-4.34.1/Response/Regular/RowError.lean) | Uniform error bound on every row, with a zero-input convention |
| [centre_energy](../../../lean/lean-4.34.1/Response/Regular/CentreEnergy.lean) | Both weighted estimates with constants two and six |
| [uniform_centre_energy](../../../lean/lean-4.34.1/Response/Regular/CentreBounds.lean) | Actual paired words in the whole fixed-point window |
| [masked_weight](../../../lean/lean-4.34.1/Response/Regular/MaskSize.lean) | Both one-coordinate replacements and the double mask at total cost $2400k$ |
| [soft_weight](../../../lean/lean-4.34.1/Response/Regular/BasicWeights.lean) | Soft centre weight from one-coordinate bounds |
| [basic_weights](../../../lean/lean-4.34.1/Response/Regular/BasicWeights.lean) | Uniform weighted squared deviation and the smaller soft-row term |
| [centre_margins](../../../lean/lean-4.34.1/Response/Regular/CentreMargins.lean) | Marginal upper bounds for every coupling of valid planted words |
| [row_costs](../../../lean/lean-4.34.1/Response/Regular/RowCosts.lean) | All four weighted costs from deterministic masses and averaged energy |
| [square_price_bound](../../../lean/lean-4.34.1/Response/Regular/WordCosts.lean) | Port entropy and displacement absorbed into $D_0+dE$ |
| [finite_word_costs](../../../lean/lean-4.34.1/Response/Regular/FiniteWordCosts.lean) | Full weighted moment estimates for the concrete word model |
| [uniform_word_costs](../../../lean/lean-4.34.1/Response/Regular/UniformWordCosts.lean) | Window-uniform weighted moments without a symmetry hypothesis |
| [derivative_price](../../../lean/lean-4.34.1/Response/Regular/DerivativePrice.lean) | Second-moment bound from the pointwise derivative inequality |
| [summed_price](../../../lean/lean-4.34.1/Response/Regular/SummedPrice.lean) | Weighted summation of derivatives and the quadratic error |
| [price_vanishes](../../../lean/lean-4.34.1/Response/Regular/PriceLimit.lean) | Exact vanishing coefficient with a quarter-power remainder loss |
| [pointwise_sum](../../../lean/lean-4.34.1/Response/Regular/PointwiseSum.lean) | Explicit pointwise allowances for exceptional hard and soft rows |
| [uniform_pointwise](../../../lean/lean-4.34.1/Response/Regular/PointwiseCriterion.lean) | Reduction of the low-overlap strictness problem to two inequalities per centre label |
| [exactly_two_missing](../../../lean/lean-4.34.1/Response/Regular/TwoMissing.lean) | The exact two-colour missing probability as a second difference of validity probabilities. |
| [missing_pair_bound](../../../lean/lean-4.34.1/Response/Regular/TwoMissing.lean) | Disjoint unordered missing pairs bound the product of this probability and the pair count by Y. |
| [switch_bound](../../../lean/lean-4.34.1/Response/Regular/SwitchRate.lean) | Uniform finite conditional switching rate bound 2/(k(k−1)). |
| [switched_mass](../../../lean/lean-4.34.1/Response/Regular/SwitchedMass.lean) | The joint probability of a hard centre, soft output and another hard input at one slot. |
| [hard_joint](../../../lean/lean-4.34.1/Response/Regular/HardJoint.lean) | Single-coordinate conditional transition law to a hard centre. |
| [joint_factor](../../../lean/lean-4.34.1/Response/Regular/JointFactor.lean) | Joint centre and directed port law, including the wildcard centre. |
| [paired_joint](../../../lean/lean-4.34.1/Response/Regular/PairedJoint.lean) | Tensorization of the centre and directed port law on the actual paired star. |
| [transfer_deriv](../../../lean/lean-4.34.1/Response/Regular/TransferDeriv.lean) | Exact derivative of a conditional product on the paired star as a sum over directed port labels. |
| [split_transfer](../../../lean/lean-4.34.1/Response/Regular/SplitTransfer.lean) | The three surviving terms after using the zero sum of every row shift. |
| [scaled_soft_correction](../../../lean/lean-4.34.1/Response/Regular/SoftCorrection.lean) | Pointwise conditional soft-source estimate valid for either type of input. |
| [restricted_correction](../../../lean/lean-4.34.1/Response/Regular/RawRow.lean) | Cauchy bound for the raw correction restricted to an arbitrary set of inputs. |
| [capped_soft_row](../../../lean/lean-4.34.1/Response/Regular/CappedSoftRow.lean) | Restricted error including replacement, and a lower estimate at hard inputs. |
| [hard_normalizer](../../../lean/lean-4.34.1/Response/Regular/HardNormalizer.lean) | Uniform lower bound for the normalizer by exclusion of four coordinate lines. |
| [shifted_restriction](../../../lean/lean-4.34.1/Response/Regular/ShiftedRestriction.lean) | Signed marginal error after renormalization. |
| [shifted_variation](../../../lean/lean-4.34.1/Response/Regular/ShiftedVariation.lean) | Full variation bound after renormalization. |
| [line_response](../../../lean/lean-4.34.1/Response/Regular/LineResponse.lean) | A signed one-line estimate using exact cancellation of the kernel constant. |
| [tensor_lines](../../../lean/lean-4.34.1/Response/Regular/TensorLines.lean) | Mass bounds and signed response on either coordinate of the tensor. |
| [normalized_line](../../../lean/lean-4.34.1/Response/Regular/NormalizedLine.lean) | Explicit constants for variation and signed line mass at the two relevant scales. |
| [soft_lines](../../../lean/lean-4.34.1/Response/Regular/SoftLines.lean) | Both estimates on the actual shifted capped test for every soft source. |
| [single_jump](../../../lean/lean-4.34.1/Response/Regular/SingleJump.lean) | Signed one-coordinate jump for a hard or wildcard centre. |
| [double_jump](../../../lean/lean-4.34.1/Response/Regular/DoubleJump.lean) | Two-coordinate jump using only total variation. |
| [switch_coefficients](../../../lean/lean-4.34.1/Response/Regular/SwitchCoefficients.lean) | Explicit first and second switching factors, including the centre and port mass ratio. |
| [line_epsilon](../../../lean/lean-4.34.1/Response/Regular/SwitchCoefficients.lean) | Choice of inverse cap error 128/log(k)^5. |
| [derivative_sum_bound](../../../lean/lean-4.34.1/Response/Regular/DerivativeSum.lean) | Absorption of the three jump terms into (P) for every A at least 20000000. |
| [transfer_bound](../../../lean/lean-4.34.1/Response/Regular/TransferBound.lean) | Bound for the normalized derivative using the exact transfer formula. |
| [derivative_estimate](../../../lean/lean-4.34.1/Response/Regular/DerivativeEstimate.lean) | Finite derivative inequality for the actual capped port law. |
| [uniform_derivative](../../../lean/lean-4.34.1/Response/Regular/UniformDerivative.lean) | Full (P) throughout the prescribed window for all couplings with symmetric port table. |
| [uniform_remainder](../../../lean/lean-4.34.1/Response/Regular/RemainderCriterion.lean) | Low-overlap strictness from (Q) alone under the stated original hypotheses. |
| [single_colour_pins](../../../lean/lean-4.34.1/Response/Regular/SingleColourPins.lean) | One-colour inversion for required colours and eligible singleton switches. |
| [all_colours_pins](../../../lean/lean-4.34.1/Response/Regular/AllColourPins.lean) | Factorization by the slots carrying each colour. |
| [pin_slots_factor](../../../lean/lean-4.34.1/Response/Regular/PinSlots.lean) | Factorization of absence and designated singleton constraints by slot. |
| [two_miss_on_word](../../../lean/lean-4.34.1/Response/Regular/TwoMissInversion.lean) | Inclusion-exclusion for the event of at least two absent colours. |
| [hardRule](../../../lean/lean-4.34.1/Response/Regular/PinRule.lean) | Hard-coordinate expansion for arbitrary required and switchable sets. |
| [softRule](../../../lean/lean-4.34.1/Response/Regular/PinRule.lean) | Soft-coordinate expansion on any eligible palette. |
| [paired_pin_expansion](../../../lean/lean-4.34.1/Response/Regular/PairedPinExpansion.lean) | Paired word sum for arbitrary projections and heterogeneous slot weights. |
| [affine_pin_moment](../../../lean/lean-4.34.1/Response/Regular/AffinePins.lean) | Exact product of affine slot sums for the interpolation. |
| [second_remainder](../../../lean/lean-4.34.1/Response/Regular/SecondRemainder.lean) | Twice applied Rolle theorem with a common interpolation parameter. |
| [pin_remainder](../../../lean/lean-4.34.1/Response/Regular/PinRemainder.lean) | Exact two-marked-slot identity for the endpoint remainder. |
| [star_event](../../../lean/lean-4.34.1/Response/Regular/StarRule.lean) | The hard and soft rules detect the actual centre event after removing forbidden inputs. |
| [star_mark](../../../lean/lean-4.34.1/Response/Regular/StarMark.lean) | The switch flag is exactly the mark produced by deleting the slot. |
| [source_weight](../../../lean/lean-4.34.1/Response/Regular/SourceWeight.lean) | Factorization of the planted star conditional on its centre into kernel rows and an outside multiplier. |
| [pair_weight](../../../lean/lean-4.34.1/Response/Regular/PairWeight.lean) | Product law of the two planted words as a single word of paired letters. |
| [star_test_factor](../../../lean/lean-4.34.1/Response/Regular/StarTestFactor.lean) | Full slot weight for the actual product with deleted outputs. |
| [star_pin_moment](../../../lean/lean-4.34.1/Response/Regular/StarPinMoment.lean) | Exact expansion of the actual conditional product. |
| [star_pin_remainder](../../../lean/lean-4.34.1/Response/Regular/StarPinMoment.lean) | The two-marked-slot remainder on the paired star. |
| [capped_endpoints](../../../lean/lean-4.34.1/Response/Regular/TestedEndpoints.lean) | The conditional product is one at zero and positive at one on the empirical support. |
| [pin_scale_bound](../../../lean/lean-4.34.1/Response/Regular/PinScaleBound.lean) | Uniform outside multiplier with a factor k squared for each wildcard. |
| [pin_cost_bound](../../../lean/lean-4.34.1/Response/Regular/PinCost.lean) | Logarithmic remainder estimate by the weighted sum over codes. |
| [star_bounds](../../../lean/lean-4.34.1/Response/Regular/StarBounds.lean) | Specialization to the actual capped test including its support and both endpoint values. |
| [uniform_star](../../../lean/lean-4.34.1/Response/Regular/UniformStar.lean) | Reduction of the actual remainder to the sum over codes throughout the window. |
| [discounted_embeddings](../../../lean/lean-4.34.1/Response/Regular/DiscountedEmbeddings.lean) | A weighted bound for injective encodings with a cap on total cost. |
| [recover_code](../../../lean/lean-4.34.1/Response/Regular/PinView.lean) | A pin assignment is recovered from the selected set and the slot incidences. |
| [pin_slots_stamp](../../../lean/lean-4.34.1/Response/Regular/HardView.lean) | The single-slot constraint is equality with the selected input intersection. |
| [paired_slots_limit](../../../lean/lean-4.34.1/Response/Regular/PairedSlots.lean) | Combined slot arity is at most the total number of selected colours. |
| [site_as_fiber](../../../lean/lean-4.34.1/Response/Regular/PairedSlots.lean) | Each signed slot sum is exactly a fiber mass. |
| [discounted_site_sum](../../../lean/lean-4.34.1/Response/Regular/DiscountedSite.lean) | Fixed-set sum over all placements with a discount on active colours. |
| [unmarked_charge](../../../lean/lean-4.34.1/Response/Regular/UnmarkedCharge.lean) | Separate the signed unmarked total before taking absolute pin masses. |
| [twice_as_product](../../../lean/lean-4.34.1/Response/Regular/TwiceProduct.lean) | Two derivatives as a sum of products with two replaced tests. |
| [discounted_twice](../../../lean/lean-4.34.1/Response/Regular/DiscountedTwice.lean) | The same placement bound after taking two derivatives. |
| [two_charge_bound](../../../lean/lean-4.34.1/Response/Regular/TwoCharge.lean) | Bound the retained product by a single exponential with two sites removed. |
| [charged_block](../../../lean/lean-4.34.1/Response/Regular/ChargedBlock.lean) | Fixed-set estimate for heterogeneous slot expansions without counting shared placements. |
| [covers_hard](../../../lean/lean-4.34.1/Response/Regular/CoversCodes.lean) | Every contributing hard code selects a subset of the alternatives. |
| [covers_soft](../../../lean/lean-4.34.1/Response/Regular/CoversCodes.lean) | Every contributing soft code selects at least two colours and has an exponential coefficient bound. |
| [selection_sum](../../../lean/lean-4.34.1/Response/Regular/SelectionSum.lean) | Grouping the absolute code sum by the selected sets. |
| [star_set_cost](../../../lean/lean-4.34.1/Response/Regular/StarSetCost.lean) | Elimination of all assignments to slots under an active-mass cap. |
| [raw_profile](../../../lean/lean-4.34.1/Response/Regular/RawProfile.lean) | The raw hard and soft gauge profiles, including replacement. |
| [raw_hard_line](../../../lean/lean-4.34.1/Response/Regular/RawHardLine.lean) | Raw hard-letter cap on every hard and soft source. |
| [full_normalizer](../../../lean/lean-4.34.1/Response/Regular/FullNormalizer.lean) | Lower bound t/16 on every actual normalizer. |
| [test_caps](../../../lean/lean-4.34.1/Response/Regular/TestCaps.lean) | Upper bound 160 times the cutoff divided by t for every normalized hard marginal. |
| [masked_base](../../../lean/lean-4.34.1/Response/Regular/MaskedBase.lean) | Comparison of the independent conditional row with any masked row. |
| [active_bound](../../../lean/lean-4.34.1/Response/Regular/ActiveBound.lean) | Union estimate for the absolute Boolean differences on the active input set. |
| [pin_activity](../../../lean/lean-4.34.1/Response/Regular/PinActivity.lean) | Uniform bound on active mass along the interpolation segment. |
| [discounted_star](../../../lean/lean-4.34.1/Response/Regular/DiscountedStar.lean) | Explicit choice of discount on the actual paired product. |
| [selected_bounds](../../../lean/lean-4.34.1/Response/Regular/SelectedBounds.lean) | Remainder bound on supported centre labels by a sum over two colour sets. |
| [uniform_selected](../../../lean/lean-4.34.1/Response/Regular/UniformSelected.lean) | The selected-set estimate throughout the fixed-point degree window. |
| [void_exact](../../../lean/lean-4.34.1/Response/Regular/Void.lean) | finite bit law realizes the exponential avoidance factor |
| [bit_pair_exact](../../../lean/lean-4.34.1/Response/Regular/BitPair.lean) | joint projection avoidance without independence of the two coordinates |
| [exp_pin_tail](../../../lean/lean-4.34.1/Response/Regular/ExpPinTail.lean) | exponential tail estimate over all pairs of subsets |
| [gradient_crude](../../../lean/lean-4.34.1/Response/Regular/GradientCrude.lean) | discounted derivative charge bounded by masked variations |
| [bare_law](../../../lean/lean-4.34.1/Response/Regular/BareLaw.lean) | the unmarked interpolated slot law is normalized |
| [set_tail_point](../../../lean/lean-4.34.1/Response/Regular/SetTailPoint.lean) | separation of the variation bound from exponential avoidance |
| [set_tail](../../../lean/lean-4.34.1/Response/Regular/SetTail.lean) | full large-set sum given one-dimensional lower bounds |
| [two_mass_lower](../../../lean/lean-4.34.1/Response/Regular/TwoMass.lean) | joint exclusion mass from marginal floors and a cell cap |
| [small_avoid](../../../lean/lean-4.34.1/Response/Regular/SmallAvoid.lean) | exponential estimate for bounded selection size |
| [frozen_charge](../../../lean/lean-4.34.1/Response/Regular/Frozen.lean) | setting both flags to false retains only the signed complement |
| [frozen_bound](../../../lean/lean-4.34.1/Response/Regular/FrozenBound.lean) | charge bound with one prescribed empty mark |
| [single_mark](../../../lean/lean-4.34.1/Response/Regular/SingleMark.lean) | union over the two possible empty marks |
| [single_block](../../../lean/lean-4.34.1/Response/Regular/SingleBlock.lean) | mixed derivative bound for at most one pinnable colour |
| [star_single_pin](../../../lean/lean-4.34.1/Response/Regular/StarSinglePin.lean) | actual star views enforce pin uniqueness |
| [refined_cost](../../../lean/lean-4.34.1/Response/Regular/RefinedCost.lean) | the selected-set cost with the new mixed term |
| [discounted_refined](../../../lean/lean-4.34.1/Response/Regular/SelectedBounds.lean) | the actual test uses the improved cost on small hard selections |
| [charge_dual](../../../lean/lean-4.34.1/Response/Regular/ChargeDual.lean) | bounded signed test for the discounted charge |
| [exterior_bound](../../../lean/lean-4.34.1/Response/Regular/ExteriorBound.lean) | inclusion-exclusion on the complement for a zero-sum row |
| [signed_charge](../../../lean/lean-4.34.1/Response/Regular/SignedCharge.lean) | the four possible stamp types retain signed line sums |
| [switch_left_line](../../../lean/lean-4.34.1/Response/Regular/SwitchLines.lean) | exact ratio on an eligible switched line |
| [switch_line_bound](../../../lean/lean-4.34.1/Response/Regular/SwitchLineBound.lean) | signed projected derivative estimates for both coordinates |
| [switched_cells](../../../lean/lean-4.34.1/Response/Regular/SwitchedCells.lean) | all mixed difference cells are bounded by the masked rows |
| [priced_gradients](../../../lean/lean-4.34.1/Response/Regular/PricedGradients.lean) | actual derivative charges from direct and switched lines and cells |
| [weighted_incidences](../../../lean/lean-4.34.1/Response/Regular/WeightedSelections.lean) | distinguished-letter subset injection |
| [row_weight](../../../lean/lean-4.34.1/Response/Regular/SubMean.lean) | one power of the weight for a selected line |
| [cell_weight](../../../lean/lean-4.34.1/Response/Regular/CellWeight.lean) | two powers of the weight for an intersection cell |
| [mean_cells_sq](../../../lean/lean-4.34.1/Response/Regular/MeanCells.lean) | squared selected-cell cost over bounded sets |
| [no_hard_pin](../../../lean/lean-4.34.1/Response/Regular/NoHardPin.lean) | without hard selections the active charge vanishes |
| [mark_square_bound](../../../lean/lean-4.34.1/Response/Regular/MarkSquare.lean) | combine zero, one and several hard selections |
| [graded_mark](../../../lean/lean-4.34.1/Response/Regular/GradedMark.lean) | extract the extra power in the switched-square term |
| [short_mark](../../../lean/lean-4.34.1/Response/Regular/ShortMark.lean) | pointwise exponential rate on a regular row |
| [short_sum](../../../lean/lean-4.34.1/Response/Regular/ShortSum.lean) | extend to all subsets only after substituting the admissible bounds |
| [short_all](../../../lean/lean-4.34.1/Response/Regular/ShortRules.lean) | summed squared cost for a finite family of masks |
| [short_changed](../../../lean/lean-4.34.1/Response/Regular/SelectionMoments.lean) | mask combination for the switched derivative |
| [regular_short](../../../lean/lean-4.34.1/Response/Regular/RegularShort.lean) | all bounded-size terms on a regular row |
| [regular_sum](../../../lean/lean-4.34.1/Response/Regular/RegularSum.lean) | all actual regular-row selections from signed moments and variations |
| [tensor_squares](../../../lean/lean-4.34.1/Response/Regular/TensorSquares.lean) | signed sums on all strips of the empirical reference |
| [normalized_group_sq](../../../lean/lean-4.34.1/Response/Regular/NormalizedGroupSq.lean) | squared deviation after changing mass |
| [normalized_squares](../../../lean/lean-4.34.1/Response/Regular/NormalizedSquares.lean) | joint and projected square norms of normalized tables |
| [restricted_squares](../../../lean/lean-4.34.1/Response/Regular/RestrictedSquares.lean) | Hellinger distance only uses a cap on the specified bins |
| [hard_profile](../../../lean/lean-4.34.1/Response/Regular/HardProfile.lean) | squared hard lines, hard cells and the full table |
| [raw_hellinger](../../../lean/lean-4.34.1/Response/Regular/RawHellinger.lean) | the cap and row replacement preserve the Hellinger bound |
| [reference_profile](../../../lean/lean-4.34.1/Response/Regular/ReferenceProfile.lean) | projected perturbation estimates after tensor normalization |
| [scale_profile](../../../lean/lean-4.34.1/Response/Regular/ScaleProfile.lean) | rewrite the deviation bounds in the row energy |
| [shift_profile](../../../lean/lean-4.34.1/Response/Regular/ShiftProfile.lean) | all actual rows have the required squared norm bounds |
| [base_moments](../../../lean/lean-4.34.1/Response/Regular/ProfileMoments.lean) | the direct moment bound in row energy |
| [mask_moments](../../../lean/lean-4.34.1/Response/Regular/MaskMoments.lean) | the sum of all switched moment bounds in masked energies |
| [profile_variation](../../../lean/lean-4.34.1/Response/Regular/ProfileVariation.lean) | the complete tail variation in masked energies |
| [regular_energy](../../../lean/lean-4.34.1/Response/Regular/RegularEnergy.lean) | regular-row finite estimate depending only on scalar energies and parameters |
| [short_cross](../../../lean/lean-4.34.1/Response/Regular/ShortCross.lean) | Cauchy on both weighted powersets with the size cutoff |
| [graded_hard](../../../lean/lean-4.34.1/Response/Regular/GradedHard.lean) | zero derivative for the empty choice and a retained mixed term |
| [short_hard_mark](../../../lean/lean-4.34.1/Response/Regular/ShortHardMark.lean) | bounded-size estimate with the hard mixed product |
| [short_hard_sum](../../../lean/lean-4.34.1/Response/Regular/ShortHardSum.lean) | sum the mixed terms after substitution of admissible upper bounds |
| [both_moments](../../../lean/lean-4.34.1/Response/Regular/BothMoments.lean) | common coefficient for both signed second moments |
| [hard_short_energy](../../../lean/lean-4.34.1/Response/Regular/HardShortEnergy.lean) | hard selections retain the cross term in the row energies |
| [hard_energy](../../../lean/lean-4.34.1/Response/Regular/HardEnergy.lean) | finite hard row bound including the full tail |
| [uniform_regular_rows](../../../lean/lean-4.34.1/Response/Regular/UniformRegularRows.lean) | actual endpoint estimate for any regular row in the full window |
| [hard_out_small](../../../lean/lean-4.34.1/Response/Regular/HardOutSmall.lean) | transfer the hard centre cutoff to the outgoing port marginal |
| [near_one_kernel](../../../lean/lean-4.34.1/Response/Regular/NearOneKernel.lean) | explicit kernel estimates from the balanced fixed point |
| [diffuse_strip](../../../lean/lean-4.34.1/Response/Regular/DiffuseStrip.lean) | eligible tensor marginal loses only one small excluded cell |
| [diffuse_input](../../../lean/lean-4.34.1/Response/Regular/DiffuseInput.lean) | regular normalized reference distribution |
| [diffuse_actual](../../../lean/lean-4.34.1/Response/Regular/DiffuseActual.lean) | both empirical and reference table bounds on hard cells |
| [input_mass_floor](../../../lean/lean-4.34.1/Response/Regular/InputFloor.lean) | one-sided root inequality with numerical constants |
| [regular_transfer](../../../lean/lean-4.34.1/Response/Regular/RegularTransfer.lean) | Hellinger perturbation preserves regularity at the relaxed thresholds |
| [regular_segment](../../../lean/lean-4.34.1/Response/Regular/RegularSegment.lean) | all interpolation points retain the thresholds |
| [scarce_bound](../../../lean/lean-4.34.1/Response/Regular/ScarceBound.lean) | count the small hard marginals on large-error labels |
| [hard_input_rows](../../../lean/lean-4.34.1/Response/Regular/HardInputRows.lean) | finite hard-row input criteria |
| [uniform_hard_rows](../../../lean/lean-4.34.1/Response/Regular/UniformHardRows.lean) | the hard-row split in the fixed-point window |
| [endpoint_block](../../../lean/lean-4.34.1/Response/Regular/EndpointBlock.lean) | unmarked placement estimate on one selection block |
| [omit_subsets](../../../lean/lean-4.34.1/Response/Regular/OmitSubsets.lean) | discard exceptional coordinates under an antitone weight |
| [bad_subset_pair](../../../lean/lean-4.34.1/Response/Regular/BadSubsetPair.lean) | joint omission cost with two exceptional sets |
| [defective_avoidance](../../../lean/lean-4.34.1/Response/Regular/DefectiveAvoidance.lean) | exponential sum allowing deficient marginals |
| [endpoint_sets](../../../lean/lean-4.34.1/Response/Regular/EndpointSets.lean) | from the actual endpoint to selected sets without derivatives |
| [scarce_avoidance](../../../lean/lean-4.34.1/Response/Regular/ScarceAvoidance.lean) | deficient-letter count controls hard-centre selections |
| [hard_endpoint_log](../../../lean/lean-4.34.1/Response/Regular/HardEndpointLog.lean) | finite logarithm bound at every supported hard centre |
| [uniform_scale_data](../../../lean/lean-4.34.1/Response/Regular/ScaleData.lean) | normalization and kernel estimates in the fixed-point window |
| [endpoint_inputs](../../../lean/lean-4.34.1/Response/Regular/EndpointInputs.lean) | endpoint activation and scale bounds from the empirical law |
| [uniform_hard_log](../../../lean/lean-4.34.1/Response/Regular/UniformHardLog.lean) | the actual hard endpoint logarithm with no small-error restriction |
| [polylog_rate](../../../lean/lean-4.34.1/Response/Regular/PolylogRate.lean) | uniform domination of fixed powers of the logarithm |
| [uniform_discount](../../../lean/lean-4.34.1/Response/Regular/DiscountRate.lean) | the discount is eventually below every positive power |
| [uniform_penalty](../../../lean/lean-4.34.1/Response/Regular/PenaltySmall.lean) | endpoint logarithm plus one is absorbed for large-error rows |
| [bounded_sizes](../../../lean/lean-4.34.1/Response/Regular/BoundedSizes.lean) | uniform constants for all three row sizes |
| [uniform_unit_derivative](../../../lean/lean-4.34.1/Response/Regular/UnitDerivative.lean) | the local derivative bound is eventually at most one |
| [uniform_hard_large](../../../lean/lean-4.34.1/Response/Regular/UniformHardLarge.lean) | full required local remainder bound on every large-error hard centre |
| [regular_decay](../../../lean/lean-4.34.1/Response/Regular/RegularDecay.lean) | Substitute the explicit interpolation floors into the bounded and tail exponents. |
| [moment_coefficient](../../../lean/lean-4.34.1/Response/Regular/MomentCoefficient.lean) | Absorb the marked-slot coefficient into the fourth power of the hundredth root. |
| [regular_tail_small](../../../lean/lean-4.34.1/Response/Regular/RegularTailSmall.lean) | Absorb the entire tail with count threshold 64. |
| [uniform_scales](../../../lean/lean-4.34.1/Response/Regular/RegularScales.lean) | Uniform joint rates in the degree window. |
| [hard_price_small](../../../lean/lean-4.34.1/Response/Regular/HardPriceSmall.lean) | Hard regular price after scalar substitution. |
| [soft_price_small](../../../lean/lean-4.34.1/Response/Regular/SoftPriceSmall.lean) | Wildcard price with either two or four compulsory selections. |
| [scale_price](../../../lean/lean-4.34.1/Response/Regular/ScalePrice.lean) | Combine both scales under a common charge. |
| [uniform_regular_local](../../../lean/lean-4.34.1/Response/Regular/UniformRegularLocal.lean) | Endpoint remainder bound for all regular inputs. |
| [uniform_exceptional](../../../lean/lean-4.34.1/Response/Regular/ExceptionalCriterion.lean) | Reduce low overlap to irregular wildcard sources alone. |
| [weighted_avoid](../../../lean/lean-4.34.1/Response/Regular/WeightedAvoid.lean) | Charge the joint mass to the individual marginals through order 128. |
| [marked_product](../../../lean/lean-4.34.1/Response/Regular/MarkedProduct.lean) | Control a weighted subset sum by counts of deficient colours. |
| [two_activities](../../../lean/lean-4.34.1/Response/Regular/TwoActivities.lean) | Combine two weights without changing the set expansion. |
| [envelope_floors](../../../lean/lean-4.34.1/Response/Regular/SoftEnvelope.lean) | Two counts for the deficient marginals from one mass bound. |
| [soft_activity](../../../lean/lean-4.34.1/Response/Regular/SoftActivity.lean) | Sum the endpoint exponential with the compulsory missing colours. |
| [soft_decay](../../../lean/lean-4.34.1/Response/Regular/SoftDecay.lean) | Verify both weights and the Poisson tail scale. |
| [uniform_soft_rates](../../../lean/lean-4.34.1/Response/Regular/UniformSoftRates.lean) | Eventual endpoint rates at every degree in the window. |
| [wild_endpoint_log](../../../lean/lean-4.34.1/Response/Regular/WildEndpointLog.lean) | Recover the logarithm after the selection sum. |
| [uniform_wild_log](../../../lean/lean-4.34.1/Response/Regular/UniformWildLog.lean) | Uniform endpoint remainder under mixed mass and joint cell bounds. |
| [uniform_fine_balance](../../../lean/lean-4.34.1/Response/Regular/FineBalance.lean) | Uniform sharp port and centre scales, including the complementary cap. |
| [wild_raw_hard](../../../lean/lean-4.34.1/Response/Regular/WildRawHard.lean) | Multiplicative control of the raw mass at hard targets. |
| [wild_upper](../../../lean/lean-4.34.1/Response/Regular/WildUpper.lean) | Uniform upper bound for the raw wildcard normalizer. |
| [retained_margin](../../../lean/lean-4.34.1/Response/Regular/MixedProfile.lean) | Recover each marginal after losing the mixed cell and the incompatible hard cell. |
| [profile_of_ratios](../../../lean/lean-4.34.1/Response/Regular/ProfileRatios.lean) | Recover a pair of marginal profiles together with the joint cell cap. |
| [profile_regular](../../../lean/lean-4.34.1/Response/Regular/ProfileRatios.lean) | Small mixed cells imply a regular input. |
| [mixed_profile](../../../lean/lean-4.34.1/Response/Regular/NormalizedMixed.lean) | From the raw kernel bounds to a normalized profile. |
| [sharp_actual](../../../lean/lean-4.34.1/Response/Regular/SharpActual.lean) | The overlap cap supplies sharp hard cell estimates in the actual and independent laws. |
| [raw_mixed_profile](../../../lean/lean-4.34.1/Response/Regular/RawMixedProfile.lean) | Verify the mixed profile for every actual wildcard row. |
| [reference_regular](../../../lean/lean-4.34.1/Response/Regular/ReferenceRegular.lean) | Check the reference endpoint on every source. |
| [uniform_wild_rows](../../../lean/lean-4.34.1/Response/Regular/UniformWildRows.lean) | Uniform remainder and small-mixed regularity in all supported wildcard rows. |
| [count_transfer](../../../lean/lean-4.34.1/Response/Regular/CountTransfer.lean) | Monotonicity of wildcard count minus one cell indicator under slot deletion. |
| [port_centre_upper](../../../lean/lean-4.34.1/Response/Regular/PortCentreUpper.lean) | Uniform cellwise upper bound by the centre mass and both wildcard increments. |
| [heavy_cost](../../../lean/lean-4.34.1/Response/Regular/HeavyCost.lean) | Entropy cost of a large mixed output cell. |
| [mixed_charge](../../../lean/lean-4.34.1/Response/Regular/MixedCharge.lean) | Payment for the exceptional logarithm from centre entropy. |
| [uniform_low_overlap](../../../lean/lean-4.34.1/Response/Regular/LowOverlap.lean) | Warning II (1) for actual paired stars, uniformly for all fixed points in the window. |
| [uniform_ordinary_window](../../../lean/lean-4.34.1/Response/Regular/OrdinaryWindow.lean) | Place the regular critical degrees in the common overlap window. |
| [matrix_exponent](../../../lean/lean-4.34.1/Response/Regular/CellExponent.lean) | Convert the exact colour-pair exponent to the mean of ordinary row values, including zero cells. |
| [middle_exponent](../../../lean/lean-4.34.1/Response/Regular/MiddleExponent.lean) | Apply the common gap to get the absolute 0.606/k upper bound. |
| [legal_rate](../../../lean/lean-4.34.1/Response/Regular/BalancedMatrix.lean) | Relate the allowed pairing mass to the colour overlap entries. |
| [proper_extensions](../../../lean/lean-4.34.1/Response/Regular/ProperExtensions.lean) | Remove the exponential penalty by a limit for proper extensions. |
| [regular_socket_type](../../../lean/lean-4.34.1/Response/Regular/SocketType.lean) | Verify the socket histogram from the vertex histogram and exact regularity. |
| [ordinary_pair_bound](../../../lean/lean-4.34.1/Response/Regular/OrdinaryPairBound.lean) | First-moment upper bound at each empirical type under uniform socket shuffling. |
| [balanced_pairs](../../../lean/lean-4.34.1/Response/Regular/OrdinaryPairBound.lean) | Uniform bound on the number of balanced proper extension pairs of a fixed intermediate type. |
| [law_subsequence](../../../lean/lean-4.34.1/Response/Regular/LawSubsequence.lean) | Coordinatewise subsequential compactness for laws on any fixed finite alphabet. |
| [pair_rate_limit](../../../lean/lean-4.34.1/Response/Regular/LawSubsequence.lean) | Continuity of the ordinary-pair exponent including zero histogram cells. |
| [almost_unit_limit](../../../lean/lean-4.34.1/Response/Regular/AlmostUnit.lean) | Rounding errors tending to zero give a doubly stochastic limit. |
| [middle_case_limit](../../../lean/lean-4.34.1/Response/Regular/AlmostUnit.lean) | The intermediate row conditions persist in the limit. |
| [near_middle](../../../lean/lean-4.34.1/Response/Regular/NearMiddle.lean) | Uniform strict margin for nearly balanced types. |
| [classify_sum](../../../lean/lean-4.34.1/Response/Regular/Classify.lean) | Sum over an arbitrary finite set of possible labels. |
| [histogram_sum](../../../lean/lean-4.34.1/Response/Regular/Classify.lean) | Aggregate bounds for equal histograms, allowing extra marks. |
| [all_middle_types](../../../lean/lean-4.34.1/Response/Regular/MiddleTypes.lean) | Ordinary count for all intermediate types with explicit polynomial factors. |
| [polynomial_payment](../../../lean/lean-4.34.1/Response/Regular/PolynomialPayment.lean) | Absorb both type factors in arbitrary positive exponential slack. |
| [ordinary_middle](../../../lean/lean-4.34.1/Response/Regular/OrdinaryMiddle.lean) | Uniform expected proper-pair bound from measured overlap with fixed rounding tolerance. |
| [shuffled_transfer](../../../lean/lean-4.34.1/Response/Regular/IncidenceTransfer.lean) | Compare two families by extension and preimage weights under one shuffle. |
| [intermediate_transfer](../../../lean/lean-4.34.1/Response/Regular/IntermediateTransfer.lean) | Exponential suppression given both incidence bounds and the overlap restriction. |
| [forest_pairs](../../../lean/lean-4.34.1/Response/Regular/ForestPairs.lean) | Two-fold count with zero exceptional vertices and exact short-cycle bit loss. |
| [bit_saving](../../../lean/lean-4.34.1/Response/Regular/BitSaving.lean) | Convert the isolated-vertex surplus into the required exponential gain. |
| [proper_pair_mem](../../../lean/lean-4.34.1/Response/Regular/SlotNet.lean) | Simultaneously proper list extensions give a zero-clash assignment. |
| [forest_cover_bound](../../../lean/lean-4.34.1/Response/Regular/ForestCover.lean) | Charge eligible warning pairs to proper paired colourings on each socket realization. |
| [forest_middle](../../../lean/lean-4.34.1/Response/Regular/ForestMiddle.lean) | Average over the actual matching permutation once the extension family is in the middle range. |
| [overlap_lift](../../../lean/lean-4.34.1/Response/Regular/OverlapLift.lean) | Bound the increment of any overlap cell by two marginal increments. |
| [lifted_middle](../../../lean/lean-4.34.1/Response/Regular/LiftedMiddle.lean) | Carry the middle condition from hard centres to balanced full colourings. |
| [tested_frequency](../../../lean/lean-4.34.1/Response/Regular/TestedFrequency.lean) | Derive the frequency tolerance of every tested extension from its conditional means. |
| [warning_middle](../../../lean/lean-4.34.1/Response/Regular/WarningMiddle.lean) | Negligible contribution from all restricted middle warning pairs, without assuming extension or preimage counts. |
| [lost_support](../../../lean/lean-4.34.1/Response/Regular/LostSupport.lean) | A changed hard centre needs internal support of an alternative colour. |
| [lost_distance](../../../lean/lean-4.34.1/Response/Regular/LostDistance.lean) | Charge all centre errors to lost hard sites and net hard-count difference. |
| [hard_permutation](../../../lean/lean-4.34.1/Response/Regular/NearDistance.lean) | Recover a permutation from the large cells of the hard overlap. |
| [near_distance](../../../lean/lean-4.34.1/Response/Regular/NearDistance.lean) | Control Hamming distance under the internal support restriction. |
| [ball_count](../../../lean/lean-4.34.1/Response/Regular/BallCount.lean) | Weight exact error sets and charge the supported short sets. |
| [permutation_balls](../../../lean/lean-4.34.1/Response/Regular/PermutationBalls.lean) | Sum the centre bounds over permutations. |
| [near_pairs](../../../lean/lean-4.34.1/Response/Regular/NearPairs.lean) | Pointwise two-warning count for near pairs. |
| [near_payment](../../../lean/lean-4.34.1/Response/Regular/NearPayment.lean) | Convert the weighted count into an exponential bound. |
| [uniform_near](../../../lean/lean-4.34.1/Response/Regular/UniformNear.lean) | Arbitrarily small exponential loss per first warning. |
| [split_pairs](../../../lean/lean-4.34.1/Response/Regular/SplitPairs.lean) | Cover all ordered pairs by low, middle and near classes. |
| [pruned_near](../../../lean/lean-4.34.1/Response/Regular/Pruned.lean) | Apply the count to the retained family. |
| [pruned_second](../../../lean/lean-4.34.1/Response/Regular/PrunedSecond.lean) | Bound the restricted second moment up to the contribution of low pairs. |
| [endpoint_mark_product](../../../lean/lean-4.34.1/Response/Regular/EndpointMarks.lean) | Multiply vertex prices over incidence fibres, counting a loop twice. |
| [marked_families](../../../lean/lean-4.34.1/Response/Regular/MarkedFamilies.lean) | A product bound on the weighted sum over all admissible edge subsets. |
| [two_marks](../../../lean/lean-4.34.1/Response/Regular/TwoMarks.lean) | Extract a linear small factor per vertex when every degree is at least two. |
| [proposal_deg](../../../lean/lean-4.34.1/Response/Regular/Proposal.lean) | Count possible endpoints of single and double slot proposals. |
| [witness_sum](../../../lean/lean-4.34.1/Response/Regular/WitnessSum.lean) | Sum over all assignments of witness colours. |
| [support_subsets](../../../lean/lean-4.34.1/Response/Regular/SupportSubsets.lean) | The subset entropy loss with an explicit constant. |
| [support_total](../../../lean/lean-4.34.1/Response/Regular/SupportTotal.lean) | Sum over all supports of a given size and all admissible first colours. |
| [support_rate](../../../lean/lean-4.34.1/Response/Regular/SupportRate.lean) | Check exponential decay under fixed star and matching constants. |
| [support_tail](../../../lean/lean-4.34.1/Response/Regular/SupportTail.lean) | Sum the resulting geometric bound for all large supports. |
| [SupportData.appears](../../../lean/lean-4.34.1/Response/Regular/SupportData.lean) | A canonical orientation records every selected slot. |
| [SupportData.covers](../../../lean/lean-4.34.1/Response/Regular/SupportCover.lean) | The actual record places at least two marks at each supported site. |
| [changes_certificate](../../../lean/lean-4.34.1/Response/Regular/ChangesCertificate.lean) | Extract the counted support, assignments and proposal set from a violation of NoLargeChanges. |
| [large_changes](../../../lean/lean-4.34.1/Response/Regular/LargeChanges.lean) | A union bound for the actual violation event with a fixed-record weight estimate. |
| [prescribed_star](../../../lean/lean-4.34.1/Response/Regular/InputMenu.lean) | Bound a single actual star with marked slots and two colours excluded elsewhere. |
| [prescribed_tape](../../../lean/lean-4.34.1/Response/Regular/PrescribedTape.lean) | Multiply the input bound on an arbitrary subset of sites in the independent star tape. |
| [SupportData.disjoint_record](../../../lean/lean-4.34.1/Response/Regular/DisjointRecord.lean) | The two named slots per record entry are all distinct, including across double proposals. |
| [SupportData.menu](../../../lean/lean-4.34.1/Response/Regular/RecordMenu.lean) | Derive the actual input menus at each site. |
| [slot_count](../../../lean/lean-4.34.1/Response/Regular/RecordMenu.lean) | Sum the site counts of constrained slots by disjointness. |
| [SupportData.exposes](../../../lean/lean-4.34.1/Response/Regular/PairTape.lean) | Read the prescribed matches and the distinct endpoint inputs from the record. |
| [fixed_record](../../../lean/lean-4.34.1/Response/Regular/FixedRecord.lean) | Combine the independent star estimate and fixed matching exposures. |
| [falling_cost](../../../lean/lean-4.34.1/Response/Regular/FallingCost.lean) | Lower bound a falling factorial uniformly up to complete exhaustion. |
| [exchange_step](../../../lean/lean-4.34.1/Response/Regular/ExchangeStep.lean) | Swap an unused socket with a prescribed endpoint without changing earlier assignments. |
| [remaining_bound](../../../lean/lean-4.34.1/Response/Regular/RemainingBound.lean) | Pay for each additional assigned pair by the unused target class. |
| [weighted_exposure](../../../lean/lean-4.34.1/Response/Regular/FreeProduct.lean) | Multiply the successive available counts exactly. |
| [prescribed_pairs](../../../lean/lean-4.34.1/Response/Regular/PrescribedPairs.lean) | Charge the same cost per assigned edge when target classes are large. |
| [oriented_pairs](../../../lean/lean-4.34.1/Response/Regular/OrientedPairs.lean) | Orient distinct-input edges to separate source and target classes. |
| [pair_tape_bound](../../../lean/lean-4.34.1/Response/Regular/TypicalTapes.lean) | Condition on the complete input tape and apply the exchange estimate. |
| [expansion_bound](../../../lean/lean-4.34.1/Response/Regular/ExpansionBound.lean) | Control all large internal changes from tape domination, class floors and exchangeability. |
| [support_inputs](../../../lean/lean-4.34.1/Response/Regular/SupportInputs.lean) | Choose the site and slot bounds explicitly in the fixed-point interval. |
| [uniform_expansion](../../../lean/lean-4.34.1/Response/Regular/UniformExpansion.lean) | Use fixed absolute constants for every degree in the regular window. |
| [signal_hard](../../../lean/lean-4.34.1/Response/Regular/TapeSignals.lean) | Identify the star signal with its missing-colour condition. |
| [valid_tape](../../../lean/lean-4.34.1/Response/Regular/ValidTape.lean) | Equivalence of network validity with prescribed input-tape outputs and centres. |
| [valid_paired](../../../lean/lean-4.34.1/Response/Regular/GroupedNet.lean) | Recover viable paired tapes from every valid warning. |
| [paired_valid](../../../lean/lean-4.34.1/Response/Regular/GroupedNet.lean) | Construct valid warnings from paired tapes. |
| [tape_switch_invariant](../../../lean/lean-4.34.1/Response/Regular/TapeSwitch.lean) | Prove conditional exchangeability by an involution of the matching permutation. |
| [reversal_probability](../../../lean/lean-4.34.1/Response/Regular/ReversalEstimate.lean) | Bound the compatibility probability by the measured law and symmetric kernel estimate. |
| [tape_mass](../../../lean/lean-4.34.1/Response/Regular/TapeMass.lean) | Convert the shuffle upper bound into planted mass domination by the independent star law. |
| [planted_typical](../../../lean/lean-4.34.1/Response/Regular/PlantedTypical.lean) | Verify the three exposure hypotheses from explicit tape restrictions. |
| [planted_expansion](../../../lean/lean-4.34.1/Response/Regular/PlantedExpansion.lean) | Apply the expansion bound on the genuine paired tape ensemble. |
| [expansion_cost](../../../lean/lean-4.34.1/Response/Regular/ExpansionCost.lean) | Absorb the polynomial and exponential costs into the tail for linear support sizes. |
| [tape_mean](../../../lean/lean-4.34.1/Response/Regular/TapeMean.lean) | Identify weighted tape events with tested warning counts under a uniform permutation. |
| [expansion_loss](../../../lean/lean-4.34.1/Response/Regular/ExpansionLoss.lean) | Exponential first-moment upper bound for large changes in the measured port window. |
| [residue_repeat](../../../lean/lean-4.34.1/Response/Regular/Residue.lean) | Every rounded defect has a bounded first occurrence. |
| [raw_balance](../../../lean/lean-4.34.1/Response/Regular/RawCount.lean) | Subtract the earlier rounded type to restore all integral constraints. |
| [balanced_integer](../../../lean/lean-4.34.1/Response/Regular/BalancedInteger.lean) | Exact size, exact balance, support and parity with bounded rounding errors. |
| [balanced_type](../../../lean/lean-4.34.1/Response/Regular/BalancedType.lean) | Two-sided multiplicative approximation of a law on a finite alphabet. |
| [hist_join](../../../lean/lean-4.34.1/Response/Regular/JoinedCounts.lean) | Compute the histogram of all slots from the word counts. |
| [half_type](../../../lean/lean-4.34.1/Response/Regular/HalfType.lean) | Obtain an empirical half-size table from parity on all but one cell. |
| [balanced_words](../../../lean/lean-4.34.1/Response/Regular/BalancedWords.lean) | Approximate any reversible induced law by realizable symmetric even counts. |
| [reversal_lower](../../../lean/lean-4.34.1/Response/Regular/ReversalLower.lean) | A polynomial lower bound on pairing relative to the product input mass. |
| [type_payment](../../../lean/lean-4.34.1/Response/Regular/TypePayment.lean) | Lower bound the independent probability of one approximating type. |
| [induced_head](../../../lean/lean-4.34.1/Response/Regular/StarDist.lean) | The induced ordered port law of the independent star equals the head table. |
| [star_profile](../../../lean/lean-4.34.1/Response/Regular/StarProfile.lean) | Construct a reversible type with half-size table at the actual fixed point for every large admissible size. |
| [StarProfile.lower](../../../lean/lean-4.34.1/Response/Regular/ProfilePorts.lean) | Verify compatibility lower bounds for every tape of the selected type. |
| [StarProfile.large](../../../lean/lean-4.34.1/Response/Regular/ProfileFloor.lean) | Verify the distinct-letter class floor on each selected tape. |
| [StarProfile.lower_mean](../../../lean/lean-4.34.1/Response/Regular/ProfileMean.lean) | An explicit polynomial-adjusted first moment lower bound for all valid warnings of the selected type. |
| [profile_first](../../../lean/lean-4.34.1/Response/Regular/ProfileFirst.lean) | Absorb the two polynomial costs into an arbitrarily small exponent. |
| [profile_expansion](../../../lean/lean-4.34.1/Response/Regular/ProfileExpansion.lean) | Existence, first moment and exponential expansion success probability for the type-conditioned planted law. |
| [Twin.independent_half](../../../lean/lean-4.34.1/Response/Regular/TwinMean.lean) | Simultaneously control local observations of a product sample indexed by components. |
| [Twin.uniform_choice](../../../lean/lean-4.34.1/Response/Regular/TwinMenus.lean) | Uniform list marginal for either entry of a randomly permuted pair. |
| [Twin.select_pair](../../../lean/lean-4.34.1/Response/Regular/TwinSelect.lean) | Fix two choices per site with averages close to all individual list means. |
| [Twin.extend_pairs](../../../lean/lean-4.34.1/Response/Regular/TwinForest.lean) | Transport both choices through the forest by reordering the two labels at each leaf. |
| [Twin.twin_assignment](../../../lean/lean-4.34.1/Response/Regular/TwinAssign.lean) | Construct one admissible extension per choice of component bits, allowing exposed endpoints. |
| [Twin.projected_count](../../../lean/lean-4.34.1/Response/Regular/TwinCoins.lean) | Count distinct extensions using the recoverable isolated bits. |
| [Twin.plenty](../../../lean/lean-4.34.1/Response/Regular/Twin.lean) | At least half the isolated factor remains at twice the tolerance, centered on uniform lists. |
| [Twin.share_uniform](../../../lean/lean-4.34.1/Response/Regular/TwinLaw.lean) | Colour exchange gives the exact uniform mean of the individual list probabilities. |
| [Twin.empirical_share](../../../lean/lean-4.34.1/Response/Regular/TwinCompare.lean) | Relative profile error transfers to every rescaled list mean. |
| [Twin.frequency](../../../lean/lean-4.34.1/Response/Regular/TwinFrequency.lean) | Obtain all margin constraints for a tested extension of the network. |
| [Twin.hard_equal_size](../../../lean/lean-4.34.1/Response/Regular/TwinCentres.lean) | The hard size is constant throughout the prescribed type. |
| [Twin.centre_bounds](../../../lean/lean-4.34.1/Response/Regular/TwinLimits.lean) | Bounds on every hard margin and the total fraction of soft vertices. |
| [Twin.pairs](../../../lean/lean-4.34.1/Response/Regular/TwinPairs.lean) | Count candidate pairs twice with individual list tests. |
| [Twin.split](../../../lean/lean-4.34.1/Response/Regular/TwinCut.lean) | Divide all pairs on the named sockets into three ranges. |
| [Twin.near_bound](../../../lean/lean-4.34.1/Response/Regular/TwinNear.lean) | Eliminate variation in the hard count and charge the nearby range. |
| [Twin.regular](../../../lean/lean-4.34.1/Response/Regular/TwinSites.lean) | Identify every incidence count in the paired tape model. |
| [Twin.cover](../../../lean/lean-4.34.1/Response/Regular/TwinCover.lean) | Pay for middle warning pairs on each paired network with ordinary pairs. |
| [Twin.second](../../../lean/lean-4.34.1/Response/Regular/TwinSecond.lean) | Only the low range remains at second order up to explicit errors for families obeying the structural cuts. |
| [SelfClass.step](../../../lean/lean-4.34.1/Response/Regular/SelfClass.lean) | Exchange one partner within a fixed matched class at a bounded test cost. |
| [SelfClass.tilt](../../../lean/lean-4.34.1/Response/Regular/SelfTilt.lean) | Bound the size-biased expectation of any observable with controlled transposition increments. |
| [SelfClass.growth](../../../lean/lean-4.34.1/Response/Regular/SelfGrowth.lean) | A socket swap changes at most four directed scores. |
| [SelfClass.variance](../../../lean/lean-4.34.1/Response/Regular/SelfVariance.lean) | Variance of every bounded nonnegative additive pairing score is at most four times its mean. |
| [Residual.self](../../../lean/lean-4.34.1/Response/Regular/ResidualClass.lean) | Instantiate matching symmetry on the double-wild sockets of each individual tape. |
| [Residual.score_eq](../../../lean/lean-4.34.1/Response/Regular/ResidualScore.lean) | Identify the active directed residual count with the bounded pairing score. |
| [Residual.mean_bound](../../../lean/lean-4.34.1/Response/Regular/ResidualMean.lean) | Estimate the target via squared counts of sockets admitting each colour. |
| [Residual.isolated_tail](../../../lean/lean-4.34.1/Response/Regular/ResidualTail.lean) | A lower tail bound for isolated soft vertices on each fixed tape. |
| [Residual.charge_sum](../../../lean/lean-4.34.1/Response/Regular/ResidualCharge.lean) | Exactly sum the weight with one wildcard and two specified colours absent. |
| [Residual.use_bound](../../../lean/lean-4.34.1/Response/Regular/ResidualUse.lean) | Every hit has a distinct second missing colour. |
| [Residual.hits_cap](../../../lean/lean-4.34.1/Response/Regular/ResidualCounts.lean) | Uniform control of incident lists and matched-class size at an exact empirical profile. |
| [Residual.scales](../../../lean/lean-4.34.1/Response/Regular/ResidualScale.lean) | The normalized residual-edge budget tends to zero uniformly in the degree window. |
| [Residual.scalar](../../../lean/lean-4.34.1/Response/Regular/ResidualScalar.lean) | Cancel both wildcard probabilities in the mean comparison. |
| [Residual.isolated_bound](../../../lean/lean-4.34.1/Response/Regular/ResidualIsolated.lean) | A uniform failure estimate for every tape in the type. |
| [Residual.transfer](../../../lean/lean-4.34.1/Response/Regular/ResidualTransfer.lean) | Disintegrate the tested first moment by incoming tape. |
| [Residual.isolation_loss](../../../lean/lean-4.34.1/Response/Regular/IsolationLoss.lean) | The isolated-vertex restriction costs a vanishing fraction of the full typed first moment. |
| [SelfClass.pin_bound](../../../lean/lean-4.34.1/Response/Regular/SelfPin.lean) | Uniform cost of specifying one partner and inherited exchangeability on deleting the pair. |
| [SelfClass.cover](../../../lean/lean-4.34.1/Response/Regular/SelfRegion.lean) | Cover one reachable region by the origin and recursively exposed branches. |
| [SelfClass.branch_partition](../../../lean/lean-4.34.1/Response/Regular/SelfPartition.lean) | Split the branch sum according to the first mate. |
| [SelfClass.payment](../../../lean/lean-4.34.1/Response/Regular/SelfLoad.lean) | Use a weighted continuation bound before exposing half the sockets. |
| [SelfClass.descend](../../../lean/lean-4.34.1/Response/Regular/SelfDescend.lean) | Geometric contraction by successive endpoint deletions without enumerating paths. |
| [SelfClass.along](../../../lean/lean-4.34.1/Response/Regular/SelfLabel.lean) | Choose component labels constant on every active undirected edge. |
| [SelfClass.block_tail](../../../lean/lean-4.34.1/Response/Regular/SelfSquares.lean) | Uniform tail bound for the sum of squared block sizes. |
| [Residual.single_blank](../../../lean/lean-4.34.1/Response/Regular/ResidualBlanks.lean) | Calculate the weighted wildcard count with a marked position. |
| [Residual.weighted_hit](../../../lean/lean-4.34.1/Response/Regular/ResidualWeighted.lean) | Pay for the list size and wildcard multiplicity with pairs of absent colours. |
| [Residual.load](../../../lean/lean-4.34.1/Response/Regular/ResidualLoad.lean) | Charge each possible continuation to a shared colour. |
| [Residual.weight_scales](../../../lean/lean-4.34.1/Response/Regular/ResidualWeightScale.lean) | Uniform contraction scale in the logarithmic degree window. |
| [Residual.light](../../../lean/lean-4.34.1/Response/Regular/ResidualLight.lean) | Convert bounds on each shared colour into the required weighted contraction. |
| [Residual.weight_payment](../../../lean/lean-4.34.1/Response/Regular/ResidualWeightPayment.lean) | Check the scalar charge against the matched-class floor. |
| [Residual.profile_light](../../../lean/lean-4.34.1/Response/Regular/ResidualProfileLight.lean) | Verify the contraction for every tape at the prescribed empirical type. |
| [Residual.compatible](../../../lean/lean-4.34.1/Response/Regular/ResidualStable.lean) | The actual component labels meet the stability requirement. |
| [Residual.block_loss](../../../lean/lean-4.34.1/Response/Regular/ResidualBlockLoss.lean) | The quadratic block cut costs at most a constant times N divided by the cutoff, relative to the typed first moment. |
| [SelfClass.hit_mean](../../../lean/lean-4.34.1/Response/Regular/SelfHit.lean) | Propagate a bound on reaching one target vertex through the branch cover. |
| [SelfClass.target_payment](../../../lean/lean-4.34.1/Response/Regular/SelfTarget.lean) | Control terminal costs by target degree and continuation costs by contraction. |
| [SelfClass.target_bound](../../../lean/lean-4.34.1/Response/Regular/SelfTargetBound.lean) | Delete pairs recursively to obtain the target-specific branch bound. |
| [SelfClass.cycle_step](../../../lean/lean-4.34.1/Response/Regular/SelfCycle.lean) | Every cyclic socket has a nonbacktracking cyclic successor. |
| [SelfClass.shrink](../../../lean/lean-4.34.1/Response/Regular/SelfShrink.lean) | Acyclic branches strictly decrease along an active nonbacktracking step. |
| [SelfClass.cycle_mean](../../../lean/lean-4.34.1/Response/Regular/SelfCycleMean.lean) | The expected number of directed cyclic sockets is bounded uniformly in network size. |
| [SelfClass.cycle_lower](../../../lean/lean-4.34.1/Response/Regular/SelfSupported.lean) | With no small supported set, exposure forces many cyclic sockets. |
| [Residual.cycle_bound](../../../lean/lean-4.34.1/Response/Regular/ResidualCycles.lean) | Apply the support estimate to every typical incoming tape. |
| [Residual.cycle_loss](../../../lean/lean-4.34.1/Response/Regular/ResidualCycleLoss.lean) | Long residual cycles without a short obstruction cost O(1/J) of the typed first moment. |
| [Coloured.equal](../../../lean/lean-4.34.1/Response/Regular/Coloured.lean) | Pinning preserves exchanges of remaining sockets with the same label. |
| [Coloured.sparse](../../../lean/lean-4.34.1/Response/Regular/ColouredRoute.lean) | Marking short returns meets every small supported set of sockets. |
| [Coloured.uniform](../../../lean/lean-4.34.1/Response/Regular/ColouredPins.lean) | Charge one possible destination by the least populated available class. |
| [Coloured.pinned_step](../../../lean/lean-4.34.1/Response/Regular/ColouredStep.lean) | Delete the first pair and split terminal and continuation terms. |
| [Coloured.reach_bound](../../../lean/lean-4.34.1/Response/Regular/ColouredBudget.lean) | A bounded-length return probability estimate for coloured matchings. |
| [Coloured.port_floor](../../../lean/lean-4.34.1/Response/Regular/ColouredProfile.lean) | Check the uniform floor for all occupied classes of a tape. |
| [Coloured.marked_tail](../../../lean/lean-4.34.1/Response/Regular/ColouredTail.lean) | Bound the number of marked sockets on a random matching. |
| [Coloured.sparse_loss](../../../lean/lean-4.34.1/Response/Regular/ColouredLoss.lean) | Bound the relative first-moment loss of the local sparsity cut. |
| [Repair.Move.fixed](../../../lean/lean-4.34.1/Response/Regular/RepairMove.lean) | Swap the mate of one cyclic socket with one untouched reserve socket. |
| [Repair.leaf](../../../lean/lean-4.34.1/Response/Regular/RepairLeaf.lean) | Neither orientation of a fresh leaf edge can be cyclic. |
| [Repair.Move.unaffected](../../../lean/lean-4.34.1/Response/Regular/RepairFresh.lean) | Every surviving cyclic socket is disjoint from the four changed sockets. |
| [Repair.Move.projected](../../../lean/lean-4.34.1/Response/Regular/RepairProject.lean) | Collapse the two new leaves to transfer reachability to the original graph. |
| [Repair.Move.decreases](../../../lean/lean-4.34.1/Response/Regular/RepairDecrease.lean) | The cyclic count strictly decreases and the old endpoints are still connected. |
| [Repair.Move.mass_step](../../../lean/lean-4.34.1/Response/Regular/RepairMass.lean) | The sum of region sizes increases by at most four times the vertex count. |
| [Repair.Move.reserve_step](../../../lean/lean-4.34.1/Response/Regular/RepairReserve.lean) | Each repair loses at most four degree units from the supply of reserve orientations. |
| [Repair.choice_bound](../../../lean/lean-4.34.1/Response/Regular/RepairChoices.lean) | Count possible reverse socket pairs by degree squared times the region sum. |
| [Repair.inject](../../../lean/lean-4.34.1/Response/Regular/RepairInject.lean) | Recover the initial matching outcome and the reserve orientation from one output and two named sockets. |
| [Repair.step](../../../lean/lean-4.34.1/Response/Regular/RepairStep.lean) | Pay for one extra repair using the ratio of reverse and forward counts. |
| [Repair.finite](../../../lean/lean-4.34.1/Response/Regular/RepairFinite.lean) | Iterate to a forest in a bounded number of repairs. |
| [Repair.supply](../../../lean/lean-4.34.1/Response/Regular/RepairSupply.lean) | Count unusable orientations by charging active matches their endpoint degrees. |
| [Residual.repair_scales](../../../lean/lean-4.34.1/Response/Regular/RepairScales.lean) | The product of the list and continuation scales tends to zero. |
| [Residual.penalty_sum](../../../lean/lean-4.34.1/Response/Regular/RepairPenalty.lean) | Pay the expected degree charge via one shared colour. |
| [Residual.penalty_scalar](../../../lean/lean-4.34.1/Response/Regular/RepairScalar.lean) | Normalize using the lower bound for the double-wild class. |
| [Repair.mass_mean](../../../lean/lean-4.34.1/Response/Regular/RepairMassMean.lean) | Transfer the squared-block estimate to the exact sum of region sizes. |
| [Repair.triple](../../../lean/lean-4.34.1/Response/Regular/RepairTriple.lean) | Obtain simultaneous Markov cutoffs for three nonnegative observables. |
| [Repair.finite_count](../../../lean/lean-4.34.1/Response/Regular/RepairCount.lean) | Turn the mean estimates into a positive finite forest count. |
| [Residual.penalty_bound](../../../lean/lean-4.34.1/Response/Regular/RepairPenaltyBound.lean) | The uniform degree charge is at most one hundredth of the double-wild class size. |
| [Residual.repair](../../../lean/lean-4.34.1/Response/Regular/RepairTape.lean) | Establish a fixed factor for each exact tape by reversible counting. |
| [Residual.forest_lower](../../../lean/lean-4.34.1/Response/Regular/ForestLower.lean) | The no-exposure condition keeps a positive fraction of the full typed first moment. |
| [Twin.satisfies](../../../lean/lean-4.34.1/Response/Regular/TwinKeep.lean) | Verify every structural cut from explicit restrictions on messages. |
| [Twin.drop](../../../lean/lean-4.34.1/Response/Regular/TwinDrop.lean) | Charge the four losses in the forest count by their tested first moments. |
| [Twin.Settings.check](../../../lean/lean-4.34.1/Response/Regular/TwinSettings.lean) | Fix a sparsity length, expansion radius, isolation and tolerance budgets. |
| [Twin.errors](../../../lean/lean-4.34.1/Response/Regular/TwinErrors.lean) | All normalized losses tend to zero simultaneously. |
| [Twin.fraction](../../../lean/lean-4.34.1/Response/Regular/TwinFraction.lean) | Retain a fixed positive fraction of the full typed first moment after all restrictions. |
| [Twin.colouring](../../../lean/lean-4.34.1/Response/Regular/TwinColouring.lean) | Obtain an actual proper colouring of the paired graph from any surviving message. |
| [Twin.moments](../../../lean/lean-4.34.1/Response/Regular/TwinMoments.lean) | Prove the restricted first-moment lower bound and both off-low contributions to the second moment in the same model. |
| [Low.ref_log](../../../lean/lean-4.34.1/Response/Regular/WordLog.lean) | Expand the reference edge log probability on its support. |
| [Low.port_cost](../../../lean/lean-4.34.1/Response/Regular/LowCosts.lean) | Cancel the port log weights using reversal symmetry. |
| [Low.induced_ports](../../../lean/lean-4.34.1/Response/Regular/LowInduced.lean) | Verify the port identities and continuity for the induced law. |
| [Low.exact_bound](../../../lean/lean-4.34.1/Response/Regular/LowExact.lean) | Bound the double-star exponent at exact marginals by twice the single rate. |
| [Low.robust](../../../lean/lean-4.34.1/Response/Regular/LowRobust.lean) | Pass to nearby empirical marginals by compactness. |
| [Low.type_bound](../../../lean/lean-4.34.1/Response/Regular/LowTypes.lean) | Sum matching probabilities for all words of one type. |
| [Low.reversible](../../../lean/lean-4.34.1/Response/Regular/LowSample.lean) | Derive reversal symmetry from a compatible permutation. |
| [Low.count](../../../lean/lean-4.34.1/Response/Regular/LowCount.lean) | Sum all types with arbitrary strict exponential slack. |
| [Low.projection](../../../lean/lean-4.34.1/Response/Regular/LowProjection.lean) | Recover the type constraints on each double-star marginal. |
| [Low.cover](../../../lean/lean-4.34.1/Response/Regular/LowCover.lean) | Cover all low pairs by reversible double words in a fixed pool. |
| [Low.low_count](../../../lean/lean-4.34.1/Response/Regular/LowAverage.lean) | Bound the low-pair expectation on the actual finite sample space. |
| [Low.survival](../../../lean/lean-4.34.1/Response/Regular/LowSurvival.lean) | Finite Cauchy bound for a permutation event certified by a nonzero witness count. |
| [Low.ratio](../../../lean/lean-4.34.1/Response/Regular/LowRatio.lean) | Absorb constant and off-low errors at every nonnegative fixed rate. |
| [Low.single_rate](../../../lean/lean-4.34.1/Response/Regular/LowRate.lean) | Use the exact socket identity to normalize the typed lower bound. |
| [Low.colourable_of](../../../lean/lean-4.34.1/Response/Regular/LowColourable.lean) | Assemble the same-type first and second moments into a pairing success probability. |
| [Low.from_root](../../../lean/lean-4.34.1/Response/Regular/LowRoot.lean) | Verify all fixed-input hypotheses from a bracketed warning root. |
| [subexponential_colourability](../../../lean/lean-4.34.1/Response/Regular/Subexponential.lean) | Prove a subexponential lower bound on pairing colourability throughout the positive middle window. |
| [Pivot.hard_pivot](../../../lean/lean-4.34.1/Response/Regular/PivotHard.lean) | Two occurrences of every other colour keep a hard output fixed. |
| [Pivot.prepare](../../../lean/lean-4.34.1/Response/Regular/PivotSoft.lean) | Supply an input word accepting every allowed spare letter. |
| [Pivot.two](../../../lean/lean-4.34.1/Response/Regular/PivotStock.lean) | Coordinate the two replicas at one distinguished slot. |
| [Pivot.basis_change](../../../lean/lean-4.34.1/Response/Regular/PivotSpread.lean) | Four star atoms give any signed pair direction and zero total. |
| [Pivot.full](../../../lean/lean-4.34.1/Response/Regular/PivotBalance.lean) | Obtain all totals and all signed imbalances over the integers. |
| [Pivot.coordinates](../../../lean/lean-4.34.1/Response/Regular/PivotCoordinates.lean) | Split off a free integer kernel and affine lattice coordinates. |
| [Pivot.double](../../../lean/lean-4.34.1/Response/Regular/PivotIntegral.lean) | Check the integral splitting on the actual double stars. |
| [Pivot.ways_exact](../../../lean/lean-4.34.1/Response/Regular/PivotWays.lean) | Compute the full multinomial count from letter fibres. |
| [Pivot.projected_ways](../../../lean/lean-4.34.1/Response/Regular/PivotProject.lean) | Count lifts of words from any fixed quotient histogram. |
| [Pivot.quotient_hits](../../../lean/lean-4.34.1/Response/Regular/PivotOrbits.lean) | Identify matching histograms by their half-size orbit classes. |
| [Pivot.exact_matching](../../../lean/lean-4.34.1/Response/Regular/PivotRatio.lean) | Evaluate the matching probability given a compatible word. |
| [Pivot.realize_pairs](../../../lean/lean-4.34.1/Response/Regular/PivotRealize.lean) | Construct a compatible word with symmetric counts and even fixed entries. |
| [Pivot.even_fixed](../../../lean/lean-4.34.1/Response/Regular/PivotClasses.lean) | Check parity when only one fixed label can occur. |
| [Pivot.factorial_ratio](../../../lean/lean-4.34.1/Response/Regular/PivotFactorial.lean) | Eliminate the compatible word from the exact factorial formula. |
| [Pivot.double_diag](../../../lean/lean-4.34.1/Response/Regular/PivotDiagonal.lean) | Exclude all fixed labels except the full wildcard on double stars. |
| [Pivot.double_probability](../../../lean/lean-4.34.1/Response/Regular/PivotProbability.lean) | Derive the exact probability including the nonsymmetric case. |
| [Pivot.rate_formula](../../../lean/lean-4.34.1/Response/Regular/PivotCoefficient.lean) | Compute the exact summand from star counts alone. |
| [Pivot.single_types](../../../lean/lean-4.34.1/Response/Regular/PivotTypes.lean) | Sum over prescribed full star types in one replica. |
| [Pivot.double_types](../../../lean/lean-4.34.1/Response/Regular/PivotTypes.lean) | Sum over prescribed full star types in two replicas. |
| [Pivot.correction_limit](../../../lean/lean-4.34.1/Response/Regular/PivotStirling.lean) | Separate the exact exponential term and obtain the Stirling correction limit. |
| [Pivot.action_identity](../../../lean/lean-4.34.1/Response/Regular/PivotEnergy.lean) | Combine orbit and directed entropies with the orientation weights. |
| [Pivot.ratio_identity](../../../lean/lean-4.34.1/Response/Regular/PivotRatioIdentity.lean) | Extract exactly one half of the directed entropy in the pairing probability. |
| [Pivot.coefficient_at](../../../lean/lean-4.34.1/Response/Regular/PivotAction.lean) | Normalize the exact count of any reversible star type. |
| [Pivot.scale_limit](../../../lean/lean-4.34.1/Response/Regular/PivotScale.lean) | Pass to the multinomial prefactor along any sequence approaching a positive law. |
| [Pivot.supported](../../../lean/lean-4.34.1/Response/Regular/PivotFactor.lean) | Cancel the self orbit and account for unoccupied port orbits. |
| [Pivot.supported_limit](../../../lean/lean-4.34.1/Response/Regular/PivotPortScale.lean) | Compute the limit of the pairing prefactor on the occupied support. |
| [Pivot.extract](../../../lean/lean-4.34.1/Response/Regular/PivotCounts.lean) | Transfer the normalized coefficient identity to integer count vectors. |
| [Pivot.leading](../../../lean/lean-4.34.1/Response/Regular/PivotLeading.lean) | Obtain the sharp leading factor of each summand in the balanced type lattice. |
| [Pivot.quadratic](../../../lean/lean-4.34.1/Response/Regular/PivotQuadratic.lean) | Bound relative entropy cost by the two endpoint curvatures. |
| [Pivot.divergence_limit](../../../lean/lean-4.34.1/Response/Regular/PivotDivergence.lean) | Prove the quadratic limit including structurally zero cells. |
| [Pivot.tally](../../../lean/lean-4.34.1/Response/Regular/PivotTally.lean) | Identify the exact empirical port law from integer star counts. |
| [Pivot.cost_difference](../../../lean/lean-4.34.1/Response/Regular/PivotBase.lean) | Evaluate the entropy excess by the planted star and edge costs. |
| [Pivot.double_base](../../../lean/lean-4.34.1/Response/Regular/PivotReference.lean) | Verify the planted log formulas for both replica alphabets. |
| [Pivot.local_shift](../../../lean/lean-4.34.1/Response/Regular/PivotShift.lean) | Compute the diffusive limit of the shifted exponent. |
| [Pivot.shifted](../../../lean/lean-4.34.1/Response/Regular/PivotProjectLaw.lean) | Derive port fluctuations from the star fluctuations alone. |
| [Pivot.absent_class](../../../lean/lean-4.34.1/Response/Regular/PivotSupport.lean) | Show unused port orbits stay empty in every balanced count. |
| [Pivot.active_share](../../../lean/lean-4.34.1/Response/Regular/PivotActive.lean) | Derive the limiting frequencies of occupied non-self orbits. |
| [Pivot.double_lone](../../../lean/lean-4.34.1/Response/Regular/PivotLone.lean) | Verify the unique occupied self state in one and two replicas. |
| [Pivot.gaussian_point](../../../lean/lean-4.34.1/Response/Regular/PivotGaussian.lean) | Evaluate the Gaussian limit of the exact summand at every convergent lattice displacement. |
| [Mesh.integrate](../../../lean/lean-4.34.1/Response/Regular/MeshCell.lean) | Integrate the step function on half-open translated cells. |
| [Mesh.dominate](../../../lean/lean-4.34.1/Response/Regular/MeshBell.lean) | Bound Gaussian values by an integrable function at all cell corners. |
| [Mesh.riemann](../../../lean/lean-4.34.1/Response/Regular/MeshRiemann.lean) | Prove the moving-mesh limit by dominated convergence. |
| [Pivot.reversal](../../../lean/lean-4.34.1/Response/Regular/PivotEdges.lean) | Recover all symmetries from occupied non-self orbits. |
| [Pivot.integral_double](../../../lean/lean-4.34.1/Response/Regular/PivotSlots.lean) | Construct integral coordinates indexed by the actual reversal pairs. |
| [Mesh.cancel](../../../lean/lean-4.34.1/Response/Regular/MeshLinear.lean) | Extend inverse integer linear maps to inverse real maps. |
| [Mesh.Chart.dimension](../../../lean/lean-4.34.1/Response/Regular/MeshChart.lean) | Calculate the free rank of a chart. |
| [Mesh.Chart.offset](../../../lean/lean-4.34.1/Response/Regular/MeshOffset.lean) | Locate the planted centre in the integer chart. |
| [Mesh.Chart.realize](../../../lean/lean-4.34.1/Response/Regular/MeshTypes.lean) | Invert the integer coordinate change on nonnegative counts. |
| [Mesh.Chart.moving_counts](../../../lean/lean-4.34.1/Response/Regular/MeshMotion.lean) | Recover valid counts from any bounded convergent displacement. |
| [Mesh.Chart.sum_image](../../../lean/lean-4.34.1/Response/Regular/MeshWindow.lean) | Sum over free coordinates with no multiplicity factor. |
| [Mesh.Chart.integrate](../../../lean/lean-4.34.1/Response/Regular/MeshIntegrate.lean) | Combine the pointwise limit and integration given a uniform envelope. |
| [Pivot.sandwich](../../../lean/lean-4.34.1/Response/Regular/PivotSandwich.lean) | Bound costs between scaled quadratic forms on relative windows. |
| [Pivot.relative_ports](../../../lean/lean-4.34.1/Response/Regular/PivotRelative.lean) | Pass the star window to all projected port entries. |
| [Pivot.penalty](../../../lean/lean-4.34.1/Response/Regular/PivotPenalty.lean) | Deduct a Gaussian penalty from strict quadratic loss. |
| [Pivot.moving_prefactor](../../../lean/lean-4.34.1/Response/Regular/PivotWindowScale.lean) | Evaluate the prefactor independently of the displacement scale. |
| [Mesh.Chart.front_bound](../../../lean/lean-4.34.1/Response/Regular/MeshUniform.lean) | Bound the prefactor uniformly throughout any shrinking window. |
| [Mesh.Chart.compact](../../../lean/lean-4.34.1/Response/Regular/MeshStable.lean) | Turn negativity on free directions into a quantitative gap. |
| [Mesh.Chart.gaussian_bound](../../../lean/lean-4.34.1/Response/Regular/MeshBound.lean) | Verify the Gaussian envelope with the exact lattice offset. |
| [Mesh.Chart.sum_limit](../../../lean/lean-4.34.1/Response/Regular/MeshLimit.lean) | Compute the limit of all central types given a stable chart. |
| [Mesh.Model.local_limit](../../../lean/lean-4.34.1/Response/Regular/MeshModel.lean) | Specialize the summation theorem to the single and double models. |
| [Low.isolated](../../../lean/lean-4.34.1/Response/Regular/LowIsolation.lean) | Separate exterior rates uniformly over approximate marginal laws. |
| [Low.central_bound](../../../lean/lean-4.34.1/Response/Regular/LowCentre.lean) | Enlarge the near region to the exact reversible type sum. |
| [Low.tail](../../../lean/lean-4.34.1/Response/Regular/LowTail.lean) | Pay polynomial type factors on the exterior only. |
| [Low.diagonal](../../../lean/lean-4.34.1/Response/Regular/LowDiagonal.lean) | Choose a fixed radius by a fast growing countersequence. |
| [Low.sharp](../../../lean/lean-4.34.1/Response/Regular/LowSharp.lean) | Control the full joint tape region at the Gaussian scale. |
| [Low.broad_average](../../../lean/lean-4.34.1/Response/Regular/LowBroad.lean) | Cover ordered low pairs of messages with different empirical marginals. |
| [Low.sharp_low](../../../lean/lean-4.34.1/Response/Regular/LowFull.lean) | Bound the normalized low second moment uniformly for all allowed families. |
| [Split.blocks](../../../lean/lean-4.34.1/Response/Regular/SplitMatrix.lean) | Multiply horizontally and vertically joined rectangular matrices. |
| [Split.gram](../../../lean/lean-4.34.1/Response/Regular/SplitExchange.lean) | Compare Gram determinants through a unimodular basis with different index sets. |
| [Split.volume](../../../lean/lean-4.34.1/Response/Regular/SplitVolume.lean) | Transfer the lattice volume through the constraint Gram matrix. |
| [Split.conditional](../../../lean/lean-4.34.1/Response/Regular/SplitProject.lean) | Project onto the free subspace by a full rank weighted frame. |
| [Split.schur](../../../lean/lean-4.34.1/Response/Regular/SplitSchur.lean) | Transfer positive definiteness through opposite Schur complements. |
| [Split.stability](../../../lean/lean-4.34.1/Response/Regular/SplitKernel.lean) | Compute the constrained precision determinant from the reversal determinant. |
| [Split.shift](../../../lean/lean-4.34.1/Response/Regular/SplitShift.lean) | Obtain strict Schur positivity from nonsingularity on the interpolation segment. |
| [Split.unimodular](../../../lean/lean-4.34.1/Response/Regular/SplitUnimodular.lean) | Prove unit squared volume for the lifted integral change of basis. |
| [Split.apply_left](../../../lean/lean-4.34.1/Response/Regular/SplitFrame.lean) | Identify free coordinates with the tangent map of the integral lattice. |
| [Split.compute](../../../lean/lean-4.34.1/Response/Regular/SplitCompute.lean) | Combine nonsingularity and the integer basis to verify the free precision. |
| [Split.action](../../../lean/lean-4.34.1/Response/Regular/SplitAction.lean) | Compute its quadratic form for diagonal star weights. |
| [Mesh.oriented_sum](../../../lean/lean-4.34.1/Response/Regular/MeshOrient.lean) | Resolve active labels into the lone loop and distinct reversal pairs. |
| [Mesh.minus_eq](../../../lean/lean-4.34.1/Response/Regular/MeshSlotMap.lean) | Identify the signed slot constraints in the integer chart. |
| [Mesh.Chart.act_some](../../../lean/lean-4.34.1/Response/Regular/MeshSlotAct.lean) | Calculate centered counts of each reversal pair on tangent vectors. |
| [Mesh.Chart.action](../../../lean/lean-4.34.1/Response/Regular/MeshNorm.lean) | Obtain the exact model quadratic form from the precision matrix. |
| [Mesh.Chart.stable_of_path](../../../lean/lean-4.34.1/Response/Regular/MeshPath.lean) | Prove strict stability given a nonsingular signed covariance path. |
| [Mesh.gaussian](../../../lean/lean-4.34.1/Response/Regular/MeshGaussian.lean) | Integrate the full Gaussian by a positive matrix square root and Haar transport. |
| [Mesh.normalize_weights](../../../lean/lean-4.34.1/Response/Regular/MeshStock.lean) | Track the unmatched factor of two from the lone loop. |
| [Mesh.normalized](../../../lean/lean-4.34.1/Response/Regular/MeshPrice.lean) | Cancel the dimension powers in the Stirling prefactor. |
| [Mesh.Chart.mass](../../../lean/lean-4.34.1/Response/Regular/MeshMass.lean) | Evaluate the central constant by the signed determinant. |
| [Mesh.Model.path_limit](../../../lean/lean-4.34.1/Response/Regular/MeshEndpoint.lean) | Compute central sums under the explicit determinant criterion. |
| [Mesh.path_low](../../../lean/lean-4.34.1/Response/Regular/MeshEndpoint.lean) | Bind the entire low pair bound to the same determinant. |
| [Slot.actual](../../../lean/lean-4.34.1/Response/Regular/SlotRotate.lean) | Recover the actual count maps as a signed rotation plus mass. |
| [Slot.signed](../../../lean/lean-4.34.1/Response/Regular/SlotSign.lean) | Expand the signed matrix product across the two orientations. |
| [Slot.flip_eq](../../../lean/lean-4.34.1/Response/Regular/SlotFlip.lean) | Recover weighted reversal on all labels including the absent states. |
| [Slot.rotate_cases](../../../lean/lean-4.34.1/Response/Regular/SlotMetric.lean) | Compute rotation entries on active orbit representatives. |
| [Slot.complete](../../../lean/lean-4.34.1/Response/Regular/SlotIdentity.lean) | Whiten the independent-port covariance including the isolated mass row. |
| [Slot.centered_gram](../../../lean/lean-4.34.1/Response/Regular/SlotCentred.lean) | Remove the mass coordinate from the centered covariance. |
| [Slot.signed_path](../../../lean/lean-4.34.1/Response/Regular/SlotSylvester.lean) | Push the determinant to the ordered port space. |
| [Slot.covariance](../../../lean/lean-4.34.1/Response/Regular/SlotCovariance.lean) | Convert centered products to ordered factorial moments. |
| [Slot.determinant](../../../lean/lean-4.34.1/Response/Regular/SlotStep.lean) | Read off the transition with its rank-one correction. |
| [Slot.row](../../../lean/lean-4.34.1/Response/Regular/SlotRows.lean) | Evaluate the row sums of the two-slot counts. |
| [Slot.stationary](../../../lean/lean-4.34.1/Response/Regular/SlotStationary.lean) | Prove both projection identities directly from the star law. |
| [Slot.rank_one](../../../lean/lean-4.34.1/Response/Regular/SlotRank.lean) | Evaluate the one-dimensional projector determinant. |
| [Slot.path_factor](../../../lean/lean-4.34.1/Response/Regular/SlotFactor.lean) | Remove the constant direction throughout the determinant path. |
| [Slot.constant_eq](../../../lean/lean-4.34.1/Response/Regular/SlotPath.lean) | Identify the exact Gaussian mass with the reduced determinant. |
| [Slot.local_limit](../../../lean/lean-4.34.1/Response/Regular/SlotLimit.lean) | Compute the central limit from the transition criterion. |
| [Slot.low_limit](../../../lean/lean-4.34.1/Response/Regular/SlotLimit.lean) | Apply the reduced determinant criterion directly to actual low pairs. |
| [Slot.weight_perm](../../../lean/lean-4.34.1/Response/Regular/SlotReorder.lean) | Reindex warning stars by a slot permutation. |
| [Slot.averaged](../../../lean/lean-4.34.1/Response/Regular/SlotAverage.lean) | Identify the second factorial moment from any two distinct slots. |
| [Slot.single_pairs](../../../lean/lean-4.34.1/Response/Regular/SlotPermutation.lean) | Prove two-slot exchangeability for the warning alphabet. |
| [Slot.joint](../../../lean/lean-4.34.1/Response/Regular/SlotJoint.lean) | Factor the two-replica two-slot marginals. |
| [Slot.tensor_step](../../../lean/lean-4.34.1/Response/Regular/SlotReplica.lean) | Reindex the transition to the Kronecker square. |
| [Slot.right_rank](../../../lean/lean-4.34.1/Response/Regular/SlotRankProduct.lean) | Reduce the determinant with a rank-one tensor factor. |
| [Slot.pair_factor](../../../lean/lean-4.34.1/Response/Regular/SlotProduct.lean) | Factor the projected two-copy determinant by annihilating cross terms. |
| [Slot.tensor_limitRow](../../../lean/lean-4.34.1/Response/Regular/SlotProjection.lean) | Transport the stationary projector through the state permutation. |
| [Slot.double_det](../../../lean/lean-4.34.1/Response/Regular/SlotDouble.lean) | Prove the two-copy determinant is the single determinant squared times the tensor correction. |
| [Slot.Ordered.determinant](../../../lean/lean-4.34.1/Response/Regular/SlotOrdered.lean) | Expand the determinant over permutations of integer levels. |
| [Slot.Ordered.tensor](../../../lean/lean-4.34.1/Response/Regular/SlotPowers.lean) | Preserve the level filtration under tensor squares. |
| [Slot.Flag.entry](../../../lean/lean-4.34.1/Response/Regular/SlotFlag.lean) | Recover a triangular matrix from a separating family of observables. |
| [Slot.Flag.pair](../../../lean/lean-4.34.1/Response/Regular/SlotFlagDet.lean) | Compute the tensor determinant by all pairwise eigenvalue products. |
| [Slot.safe_of_flag](../../../lean/lean-4.34.1/Response/Regular/SlotSafe.lean) | Verify both spectral criteria from scalar bounds on the filtration. |
| [Slot.Read.hard_zero](../../../lean/lean-4.34.1/Response/Regular/SlotRead.lean) | Separate antisymmetric and symmetric hard coordinates. |
| [Slot.Read.inject](../../../lean/lean-4.34.1/Response/Regular/SlotDetect.lean) | Detect zero vectors from all four levels of the warning filtration. |
| [Slot.Read.evolves](../../../lean/lean-4.34.1/Response/Regular/SlotLaws.lean) | Reduce the warning filtration to five identities of the transition. |
| [Slot.matched](../../../lean/lean-4.34.1/Response/Regular/SlotTrace.lean) | Match the ratio of unpruned constants to the squared trace series. |
| [Slot.Read.conditions](../../../lean/lean-4.34.1/Response/Regular/SlotEstimates.lean) | Deduce the two required inequalities from scalar bounds. |
| [Channel.collapse](../../../lean/lean-4.34.1/Response/Regular/ChannelTails.lean) | Evaluate a marked two-slot test on a specified word. |
| [Channel.conditional](../../../lean/lean-4.34.1/Response/Regular/ChannelConditional.lean) | Condition a random planted star on its reversed first port. |
| [Channel.action](../../../lean/lean-4.34.1/Response/Regular/ChannelRest.lean) | Calculate the transition by one marked letter and its remaining tail. |
| [Channel.delta](../../../lean/lean-4.34.1/Response/Regular/ChannelHardDelta.lean) | Identify the exact two-miss event changing the hard response. |
| [Channel.hard_step](../../../lean/lean-4.34.1/Response/Regular/ChannelHardStep.lean) | Swap hard differences with coefficient D. |
| [Channel.seen](../../../lean/lean-4.34.1/Response/Regular/ChannelSeen.lean) | Classify the hard response produced by one new colour. |
| [Channel.soft_term](../../../lean/lean-4.34.1/Response/Regular/ChannelSoftDelta.lean) | Isolate the wildcard contribution on the kernel of hard differences. |
| [Channel.soft_step](../../../lean/lean-4.34.1/Response/Regular/ChannelSoftStep.lean) | Prove the soft action on the first quotient. |
| [Channel.recurrences](../../../lean/lean-4.34.1/Response/Regular/ChannelRates.lean) | Advance the singleton and at-least-two missing probabilities. |
| [Channel.soft_input](../../../lean/lean-4.34.1/Response/Regular/ChannelSoftInput.lean) | Count hard letters with a wildcard response. |
| [Channel.input_hard](../../../lean/lean-4.34.1/Response/Regular/ChannelHardInput.lean) | Count hard letters with a prescribed hard response. |
| [Channel.marker_hard](../../../lean/lean-4.34.1/Response/Regular/ChannelMarker.lean) | Evaluate the conditional marker of one hard colour. |
| [Channel.dead](../../../lean/lean-4.34.1/Response/Regular/ChannelRows.lean) | Zero the row of a forbidden state. |
| [Channel.root_action](../../../lean/lean-4.34.1/Response/Regular/ChannelLift.lean) | Compute the remaining update on base differences. |
| [Channel.laws](../../../lean/lean-4.34.1/Response/Regular/ChannelLaws.lean) | Prove all five transition laws from the scalar fixed point. |
| [Channel.rare_bound](../../../lean/lean-4.34.1/Response/Regular/ChannelRare.lean) | Bound a specified pair of absent colours by the soft mass. |
| [Channel.width](../../../lean/lean-4.34.1/Response/Regular/ChannelScale.lean) | Bound the last scalar eigenvalue after cancellation. |
| [Channel.bounds](../../../lean/lean-4.34.1/Response/Regular/ChannelBounds.lean) | Verify the finite inequalities for the spectral test. |
| [Channel.ratio](../../../lean/lean-4.34.1/Response/Regular/ChannelSpectrum.lean) | Identify the ratio of the two sharp constants for the explicit spectrum. |
| [Channel.first_limit](../../../lean/lean-4.34.1/Response/Regular/ChannelSharp.lean) | Establish the sharp central single-type sum in the warning window. |
| [Channel.second_limit](../../../lean/lean-4.34.1/Response/Regular/ChannelSharp.lean) | Bound the full low-pair count with the explicit sharp constant. |

## Dependencies of the short-cycle route

The list below distinguishes the original release library and its short-cycle route from the separate research endpoint above. In particular, an unmet requirement of the short-cycle argument does not reopen the already-proved positive boundary implication from the direct pairing route.

1. The recurrence bracket, uniqueness and strict sign are checked in [the uniform window](WINDOW.md). The [quantitative rate](QUANTITATIVE.md) gives the error in (6) with an explicit constant. The [boundary analysis](BOUNDARY.md) verifies the fixed-slack inequalities for the actual locator. The full research endpoint supplies the required lower exterior probability input by a direct proof. The direct proof of the exterior cases does not import CEH or ACG as Lean assumptions. The implementation of the integer rule is separate from the Lean lemmas.
2. The [planted port marginals](PLANTED.md) are checked. The warning first and second moments still need local lattice limits, covariance and spectral estimates, tilted local Gaussian bounds and identification of the real triangular representation of the specific operators. The exact finite count ratio does not imply these limits.
3. The forest-count restriction and planted expansion are now proved at the level of exponential rates on compatible types. [Ordinary pairs](ORDINARY.md) verifies the finite pairing exponent and the matrix gap for each balanced middle type. [All measured middle types](ALL-TYPES.md) admits integer rounding and bounds the combined count, and [restricted warning pairs](WARNING-MIDDLE.md) verifies both incidence estimates on the socket model with deterministic restrictions. [The restricted second moment](PRUNED.md) also controls the near count and sums both regions. [Internal support](SUPPORT.md) proves a bound on the expansion failure probability from fixed-record costs and checks the independent input estimate. [Exposing matches](EXPOSURE.md) derives those costs and the resulting expansion failure bound from tape domination, class floors and exchangeability. [Expansion loss](EXPANSION-LOSS.md) proves all three properties and controls discarded valid warnings under the actual random pairing for explicit empirical port windows. [Rounding](ROUNDING.md) proves the integer balance and parity construction for reversible profiles and the polynomial lower bound for pairing. [Type conditioning](TYPE-EXPANSION.md) proves the matching first-moment lower bound up to arbitrary exponential slack and the relative expansion failure bound within an exact type. [Two choices](TWIN.md) obtains balanced extension counts with individual list means by an alternative finite argument. [Paired second moment](TWIN-SECOND.md) discharges the list and hard-count balance conditions on that same profile. [Isolation](ISOLATION.md) proves a relative first-moment loss of at most $4000k/N$ for the isolated-soft-vertex restriction. [Residual component sizes](BLOCK-SIZES.md) proves the relative loss bound for any squared-size cutoff on this type. [Residual cycles](RESIDUAL-CYCLES.md) controls exposure in the absence of a bounded support. [Local sparsity](SPARSITY.md) controls the full short-cycle budget. [Forest switches](FOREST-LOWER.md) give a fixed positive lower bound for absence of exposure. [Typed moments](TYPED-MOMENTS.md) assembles these estimates for one explicit family, including extraction of a proper colouring. [The finite low-pair count](LOW-COUNT.md) proves the remaining exponential bound for this second moment. Exact limiting weights on the conditioning events remain to be shown.
4. The [uniform proof of (P)](FIRST-ORDER.md) combines [slot deletion](SWITCH.md) with [signed marginals](LINES.md). The [pointwise criterion](POINTWISE.md) reduces the rest of the low-overlap argument to (Q). The [finite paired expansion](SLOT-EXPANSION.md) and the common-parameter second derivative identity are checked. The [actual star expansion](STAR-EXPANSION.md) proves endpoint positivity and bounds the logarithmic remainder by a finite sum. [Shared placements](SLOT-CHARGES.md) are controlled for fixed selected sets. The [selected-set bound](SELECTED.md) sums out all assignments for the actual test. The [finite exponential estimates](AVOIDANCE.md) bound the tail given marginal floors. [Single pin exclusion](ONE-PIN.md) retains a mixed term in the actual estimate. [Signed line estimates](SIGNED.md) bound both marked charges. The [regular-row sum](REGULAR-ROW.md) eliminates both bounded-size and tail sums. [Row energy](ROW-ENERGY.md) now bounds signed moments and variations on all rows. [Uniform regular inputs](HARD-ENERGY.md) now include the hard-hard mixed refinement. [Hard input verification](HARD-INPUT.md) handles every hard-hard row with small error and counts deficient marginals in all others. The [hard endpoint logarithm](DEFICIT.md) holds at every supported hard centre. The [large-error hard case](LARGE-HARD.md) satisfies (Q) outright. [Scalar substitutions](SCALES.md) settle every hard-hard and regular wildcard row. [The exceptional endpoint bound](WILD-ENDPOINT.md) controls the remainder on irregular wildcard sources given marginal losses and a hard cell cap. [The mixed profile](WILD-PROFILE.md) verifies these inputs for the actual wildcard rows. [The final payment](LOW-OVERLAP.md) proves (Q) in the remaining case and closes Warning II (1) uniformly for the actual star laws. The separate [ordinary overlap gap](../../shared/overlap.md) addresses the matrix optimization in §6 of Warning I. Equation numbers above (5) in earlier supporting notes refer to the uncapped draft.
5. Applying the conditioning theorem requires actual cycle limits under both laws and the matching second-moment upper bound. [Subexponential colourability](SUBEXPONENTIAL.md) gives a positive-sign lower bound for pairings throughout the middle window. This allows the success probability to tend to zero. [Integer coordinates](PIVOT.md) proves the full reversal lattice for single and double warning stars. [Exact star sums](FACTORIAL-TYPES.md) evaluates each allowed type by factorials including symmetry and parity. [Sharp prefactors](STIRLING.md) derives the exact entropy exponent and the asymptotic prefactor of each summand. [Moving lattice points](GAUSSIAN-POINT.md) gives the full Gaussian limit along each convergent displacement. [Central types](MESH.md) sums those points for each shrinking joint-type window under strict quadratic stability. [Sharp low pairs](LOW-SHARP.md) controls all low pairs under the same stability assumption, allowing different empirical types. [Constrained determinant](SPLIT.md) proves positive definiteness and the precision determinant from nonsingularity of the signed covariance path. [Exact Gaussian mass](MASS.md) specializes the path and evaluates the Gaussian integral for the actual slot counts. [Port transition](SLOT.md) converts the path to the projected port transition and computes the normalized constants given the resulting spectral criterion. [Replica determinant](REPLICA.md) factors the two-copy determinant and deduces the ratio and trace identities from a four-level test. [Exact warning transition](CHANNEL.md) verifies all five laws and scalar bounds from the fixed point and removes the spectral hypothesis from the first and low-pair limits. The tilted cycle limits needed by this route remain outside the checked code. The positive-boundary calculation alone does not settle (4); the [full original-model theorem](#full-original-model-research-theorem) also uses a negative boundary, exterior bounds and degree transfer.

For the arithmetic script, $k=100$ and $k=200$ gave the pairs $(a,B)=(916,-1)$ and $(2113,+1)$ respectively. They exercise both sign branches. They do not establish that either input exceeds the unknown asymptotic cutoff.

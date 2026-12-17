# Spin-glass proof guide

This working branch extends the [first Gaussian release](VERIFICATION.md). The [entry point](../../../lean/lean-4.34.1/proofs/spin-glass/SpinGlass.lean) and manifest now include the finite-variance theorem, both appendices and the results listed below. The previous PDF and clean build receipt still describe the first release. The final manuscript and receipt will be updated together.

## Finite-variance disorder

[Theorem 4](../../../lean/lean-4.34.1/proofs/spin-glass/FiniteVariance.lean) has one entry point, `FVOrder.theorem_four`. It assumes a real probability law with zero mean and finite positive variance, and an exponent strictly between one half and one. A positive second-moment integral entails integrability in Lean, as [proved here](../../../lean/lean-4.34.1/proofs/spin-glass/FVCompareShrink.lean).

1. The infimum is over [values](../../../lean/lean-4.34.1/proofs/spin-glass/FiniteVariance.lean) of the expected squared overlap for every independent random prior. The length and inverse temperature tend to infinity in the product order. Both interval and cycle distances are covered.
2. For an atomless law the bound is uniform over all positive lengths. For a fair sign law at length three, the [triangle obstruction](../../../lean/lean-4.34.1/proofs/spin-glass/FVTerminalTriangle.lean) gives a deficit of at least 7/144 even for constant prior.
3. [Separation](../../../lean/lean-4.34.1/proofs/spin-glass/FVExterior.lean) uses one infinite array for the two deterministic exterior signs. It includes the almost sure convergence of the fields, a nested deterministic exhaustion, failure of convergence in probability at the origin and almost sure nonmerging for local tests.

The [crossing estimate](../../../lean/lean-4.34.1/proofs/spin-glass/FVCompare.lean) contracts each input by a bounded centred amount, then restores the lost variance with independent Gaussian noise. The matched first two moments and bounded displacement before adding the noise avoid a third-moment assumption. Combine the [terminal interval estimate](../../../lean/lean-4.34.1/proofs/spin-glass/FVTerminal.lean), [multiscale induction](../../../lean/lean-4.34.1/proofs/spin-glass/FVInduction.lean) and [finite-chain estimate](../../../lean/lean-4.34.1/proofs/spin-glass/FVOrder.lean) before applying the [exterior argument](../../../lean/lean-4.34.1/proofs/spin-glass/FVExterior.lean).

## Theorem 5

[The main statement](../../../lean/lean-4.34.1/proofs/spin-glass/GibbsLimits.lean), `FVGibbs.theorem_five`, starts from the same distributional hypotheses as Theorem 4. The [state space](../../../lean/lean-4.34.1/proofs/spin-glass/FVGibbsSpec.lean) consists of probability measures in the weak topology on the full product of spins. On almost every disorder the chosen exhaustion has an asymmetric subsequential limit satisfying all the finite-region Gibbs equations. If the coupling law is symmetric, its reversal is also a limit along the same positive exterior. The magnetization oscillation holds at all sites on one event of full probability. The Gaussian version uses the same intervals as Theorem 2, including the first one.

[The maximal inequality](../../../lean/lean-4.34.1/proofs/spin-glass/FVTail.lean) applies to the actual spin law. It gives the missing input to the [subsequence selection](../../../lean/lean-4.34.1/proofs/spin-glass/FVGibbsLimit.lean). [Finite-volume balance](../../../lean/lean-4.34.1/proofs/spin-glass/FVGibbsFinite.lean) [passes to the limit](../../../lean/lean-4.34.1/proofs/spin-glass/FVGibbsFlow.lean). The [Gibbs equations](../../../lean/lean-4.34.1/proofs/spin-glass/FVDLR.lean) cover all finite sets, all functions of the pattern and all measurable integrable exterior tests.

## Other statements

| Statement | Lean entry |
| --- | --- |
| Lemma 1 and Theorem 3 for a Borel prior | [BorelTilt.signed_full and BorelTilt.positive_full](../../../lean/lean-4.34.1/proofs/spin-glass/BorelTilt.lean) |
| Hierarchical model at low and high temperature | [HEA.limits](../../../lean/lean-4.34.1/proofs/spin-glass/HEALoss.lean) and [HEA.high_temperature](../../../lean/lean-4.34.1/proofs/spin-glass/HEAHigh.lean) |
| Theorem 5, oscillation at all sites | [FVChaos.oscillation](../../../lean/lean-4.34.1/proofs/spin-glass/FVChaos.lean) |
| Theorem 5, reversal of the set of subsequential limits | [FVGibbs.reversal](../../../lean/lean-4.34.1/proofs/spin-glass/FVGibbsReversal.lean) |
| Appendix A, including the threshold equality case | [PowerTilt.power_full](../../../lean/lean-4.34.1/proofs/spin-glass/PowerTilt.lean) |
| Appendix B, a single deterministic prior sequence for both distances | [PriorCode.appendix](../../../lean/lean-4.34.1/proofs/spin-glass/PriorCode.lean) |

The two [Gaussian overlap infima](../../../lean/lean-4.34.1/proofs/spin-glass/GaussianOrder.lean), [point-pair estimates](../../../lean/lean-4.34.1/proofs/spin-glass/Transitive.lean), [sharp high-temperature constants](../../../lean/lean-4.34.1/proofs/spin-glass/SharpHotGraph.lean) and the [finite-variance rate with random weights](../../../lean/lean-4.34.1/proofs/spin-glass/FVRateIndependent.lean) are in the new import graph.

To check the pinned graph in this branch, run `python3 proofs/verify.py spin-glass -j 2` from `lean/lean-4.34.1` with the [pinned dependencies](../../../lean/lean-4.34.1/proofs/spin-glass/REPLAY.md). Use `--plan-only` for the hash and import checks without a Lean build.

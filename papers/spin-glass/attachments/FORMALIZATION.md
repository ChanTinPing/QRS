# Extending the spin-glass formalization

This branch extends the [verified Gaussian results](VERIFICATION.md). Only declarations with a proof count as completed results. The [paper](../spin-glass.pdf) and the release verifier on the main branch still describe the previous release.

## Theorem 4

For a centred, nonconstant real law with a finite second moment we need three conclusions. The mean square overlap tends to one jointly in inverse temperature and length, uniformly over independent nonzero weights on the spins. For atomless laws this holds uniformly in length. For each sufficiently low fixed positive temperature we also need failure of weak uniqueness on one infinite chain.

The following statements specify the intermediate estimates. Compiling a definition alone does not establish the estimate.

- [Crossings](../../../lean/lean-4.34.1/proofs/spin-glass/FVCompareSpec.lean) give a local estimate for two sets of signs with an arbitrary prior.
- [Terminal intervals](../../../lean/lean-4.34.1/proofs/spin-glass/FVTerminalSpec.lean) cover the final scale and the atomless fixed-length case.
- [Large volumes](../../../lean/lean-4.34.1/proofs/spin-glass/FVExteriorSpec.lean) specify the input from the finite chain to the boundary argument.

## Other results

The public release covers Lemma 1 and Theorem 3 for finite priors, the Gaussian case of equation (27) at the origin and the high-temperature bound sufficient for Theorem 1. The remaining scope includes general Borel priors, the full cycle and high-temperature estimates, the hierarchical model, the additional conclusions about Gibbs laws and oscillations, and the two appendices.

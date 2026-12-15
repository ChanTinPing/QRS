# Erdős–Rényi colouring verification

[Paper](../erdos-renyi.pdf) · [Proof supplement](../proof-supplement.pdf) · [Replay instructions](../../../lean/lean-4.34.1/proofs/er/PORTABLE-REPLAY.md) · [All projects](../../../VERIFICATION.md)

## Threshold theorem

The [theorem `er_threshold_location`](../../../lean/lean-4.34.1/proofs/er/ERThreshold.lean) proves both strict sides for each sufficiently large fixed $k$, the fixed-size analogue, and the large-density one-point result. The zero and variational criterion are linked by the [branch and crossing proofs](DENSITY.md). The [strict Lean 4.34.1 receipt (private provenance)](https://github.com/ChanTinPing/sun-prize-research/issues/29#issuecomment-7697168273) reports only `propext`, `Classical.choice` and `Quot.sound`.

At equality the result confines the chromatic number to two adjacent values with high probability. The limiting colourability probability at equality remains open here. The theorem does not cover $k=3$ or growing $k$.

## Overlap estimates

For the [regular case](../../regular/attachments/VERIFICATION.md), the proof on the research commit proceeds by direct pairing.

For both sparse colouring papers, [the mixed-overlap calculation](../../shared/overlap.md) uses the same finite matrix inequality. [The ordinary row functional and its perturbation](../../../lean/lean-4.34.1/Response/Overlap/FullGap.lean) give the gap directly from the matrix entries in an explicit large-colour window. [Degree averaging](../../../lean/lean-4.34.1/Response/ER/PoissonMatrix.lean) proves the same gap for the Poisson-weighted rows.

## Assignment counts and warning pairs

For ER, [the joint assignment count](../../../lean/lean-4.34.1/Response/ER/ExtensionPairs.lean) controls the expected number of extension pairs at fixed histograms, and [mixed_rate](../../../lean/lean-4.34.1/Response/ER/MixedRate.lean) identifies their limiting entropy bound. [The rate comparison](../../../lean/lean-4.34.1/Response/ER/RateLimit.lean) allows the empirical laws to approach their limits and a sublinear number of conflicts. [The upper bound for mixed types](../../../lean/lean-4.34.1/Response/ERLower.lean) covers the actual degree profiles under the stated balance and tail hypotheses. These modules verify intermediate steps. The final ER theorem uses the physical word-kernel proof.

For ER, [the comparison of warning pairs with ordinary colouring pairs](../../../lean/lean-4.34.1/Response/ER/Fibre.lean) includes simultaneous balance around the actual means. This particular intermediate interface takes its random-profile estimates as inputs. The supplementary [posterior route](POSTERIOR.md) includes a finite pair-transfer inequality and [a high-information fixed-channel theorem](../../../lean/lean-4.34.1/Response/ER/ChannelRate.lean).

## Fixed blocks and stationarity

The [fixed-block argument](../../shared/fixed-block.md) shared by ER and 3-SAT includes [conditional tuple decorrelation](../../../lean/lean-4.34.1/Response/Observation/Tuple.lean), [multinomial smoothing](../../../lean/lean-4.34.1/Response/Observation/Increment.lean) and [an entropy comparison for arbitrary binary encodings](../../../lean/lean-4.34.1/Response/Observation/Hamming.lean) in Lean. These local results do not by themselves establish the full planted experiments. The [3-SAT appendix](../../sat3/attachments/VERIFICATION.md#original-model-endpoint) gives the full result for that model.

[Stationarity on a finite report table](../../../lean/lean-4.34.1/Response/ERLower/QRSColourStationary.lean) assumes that the physical cavity output can be represented on that table. [Strict edge positivity on compact report spaces](../../../lean/lean-4.34.1/Response/ERLower/QRSColourCompactStrict.lean) permits continuous priors and posteriors under the stated centering and separation conditions. The [endpoint values](../../../lean/lean-4.34.1/Response/ERLower/QRSColourAnchor.lean) leave the other stationary laws to be controlled.

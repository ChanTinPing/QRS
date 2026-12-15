# The stationary posterior sign certificate

This directory concerns the middle step of the 3-SAT argument: the selected scalar law is the input, and a nonpositive posterior score is the output. It neither selects a stationary law by declaring it to be in a box nor replaces the random formula by an independent-posterior model. See the [main argument](../../README.md) and the [integer orbit reference](../planting/INTEGER-ORBIT.md).

## What matters in the proof

1. **Use an actual stationary law.** The [real-grid selection proof](../model/REAL-GRID.md) supplies the scalar fixed law in the common 72-moment box and inverse cap at the selected zero. For an independent route, the half-atom orbit version tracks the real scalar Poisson update; entry at step 105, invariance, and weak-limit passage are distinct obligations. The data table alone asserts none of these.
2. **Treat shared errors as shared.** In any one row all exponentials use the same uncertain prior moments. Keep the signed linear coefficient of each moment until *after* summing the row. In the Schur calculation an entrywise absolute-value bound before this sum can destroy the cancellation. The one-sided Taylor tail is separate from the signed first-order error.
3. **Hold the remaining coordinates fixed across faces.** Below posterior second moment .383, first enclose a box starting at zero, then pay the chamber's curvature with the upper face. Between .383 and .393 at high price, pay it with the lower face. No assertion about smooth movement of a maximizer is needed. The remaining high-moment tests use separate prices; their overlap with the other test ranges is intentional.

## Lean entry and scope

The entry is [Response.SATSign](../../../../lean/lean-4.34.1/Response/SATSign.lean), with Lean 4.34.1 and the pinned Mathlib.

| Module or declaration | Verified claim | Not inferred from this module |
|---|---|---|
| OrbitData, OrbitBounds, ActualOrbit | 72 proposed intervals, directed initialization, real squared-moment tail with its factor (1/2), weak-limit passage once the enclosure is eventual | Actual entry at step 105 or invariance |
| Exp, ExpFull, Machin, MeshBase | Directed integer bounds for the elementary exponentials and the quadrature base | The analytic moment identity and alias inequality |
| PriorPowers, InverseBudget | Exact integer powers of the authentic Poisson arm and the inverse-moment budget of the next scalar law | Approximation by the discrete surrogate |
| GammaWeights, GammaMesh, QuadratureGrid, CoeffRound, QuadratureCosts | Directed bounds for every retained Gamma weight, the signed binomial recurrence and its accumulated error, and the elementary costs in the mode and alias allowances | Proof of the analytic finite-mesh approximation, assembly of its interval update and the 105-step replay |
| MellinMajorant, MellinDerivative, InterpolationRemainder, IntInterpolation, Stencils, StencilSound | Genuine pair moment and signed rational six-node interpolation with a derivative cost paid by one squared integer moment; all 1,593 stencil locations are checked and rounding costs separated | The orbital update assembled from all signed rows and the analytic Gamma quadrature error |
| OrbitBuild, OrbitUpdate, OrbitIntercept, StripBounds, PackedError | Executable 4,256×72 update with the actual lattice intercept, strip exclusion, exact tangent enclosure and post-collection signed rounding costs proved independently | Analytic moment-to-mesh Formula (34), complete matrix semantic integration, and kernel verification of the full 105-step trace |
| OrbitBoxClosed, MellinSeries, SpectrumExpectation | The regular prior box is closed and compact; each true multiplier equals the generalized binomial series averaged over the actual prior, with a rigorous inverse-budget truncation bound | The analytic integral identity and end-to-end translation from numerical grid to the true scalar update |
| SchurData, SchurArm, SchurPrior, TransverseGram | Ten exact arithmetic rows transfer to all rows of the genuine double-armed normalized thinning matrix. For every finite restriction, the quadratic form has upper constant (960524939881 / 10^{12}), conditional on the true selected prior box. The tail follows from negative-binomial waiting times. | The separate scalar-sector response, the selected prior box itself, and the five final score estimates |
| Faces, Loss, FaceMaximizers, FaceQuadratic, FaceLoss, FaceJoin, FaceTaylor | Compact box maxima, exact coordinate slope pruning, weighted homogeneous loss prices, signed centre/gradient control, and the curvature bridges between fixed faces. The finite certificate can apply arbitrarily many simultaneous box tightenings and finish with a Schur price witness. | Validated input matrix and the actual numerical face checks needed to close the five-region sign |
| FaceRadical, FaceGrid, FaceStep, FaceInt | Exact larger-root inversion, outward floor and integer square-root rounding, signed integer row replies, and the actual simultaneous coordinate update. `gridFaceIterate` proves that every original maximum remains after any number of checked updates. | The 2,496-by-2,496 structured matrix, final integer score validation, and the links to the analytic row and tail budgets |
| FaceIntegerKernel, FaceScoreGrid, FaceScoreCell, FaceScoreTotal, FaceCertificate, FaceSchurGrid | The actual signed integer final value bounds the exact real loss score, including the directed centre loss, gradient endpoints and rounded remainder. The homogeneous row-price check and endpoint penalty minimization also have real interpretations. | An in-kernel assertion of the large matrix/trace values and their analytic matrix/tail budgets |

`(cd lean/lean-4.34.1 && lake env lean ../../papers/sat3/attachments/sign/OrbitReplay.lean)` runs the typed integer implementation and compares independently tested entrance and invariant boxes. Both checks passed in the typed implementation: 72 of 72 entries at step 105 and 72 of 72 returning into the fixed box (the first full entry occurred at step 81). Its `#eval` is a diagnostic, not imported by the checked theorem path. The independently replayed Python reference remains useful as a cross-check. It is not an axiom used by Lean. The full sign theorem requires the remaining analytic connections and certified score estimates.

## Replaying the three signed faces

From the release checkout, run:

```sh
tmp=$(mktemp -d)
SAT3_FAST=1 python3 -B papers/sat3/attachments/sign/export_faces.py "$tmp"
bash papers/sat3/attachments/sign/replay_faces_native.sh "$tmp/face_low.raw" "$tmp/face_mixed.raw"
```

The exporter uses the separately reviewed NumPy reference matrix construction
in `planting/`. The optional fast path bounds every integer partial product
within the exact format before using BLAS; omit `SAT3_FAST=1` to use signed
integer NumPy only. The compiled Lean runner uses the same integer definitions
as the proofs, rebuilds the 110 sweeps independently for each face, and checks
every final coordinate as well as the total. Its actual outputs are
`-1105148`, `-30954381`, and `-1890981` at scale `10^12`.
The transient matrix fixtures are not tracked in Git. This comparison is an
executable cross-check of the supplied matrix, not a Lean theorem about how
it was produced. It neither substitutes for the other high-posterior
certificate cases nor certifies the full result inside Lean.

## Component checks

For the high end, see [the common-warning cut](HIGH-CUT-LEAN.md), [the Poisson arms](HIGH-POISSON-LEAN.md), [the retained-arm price](HIGH-BLUE-LEAN.md) and [the conditional-price verifier](HIGH-PRICE-LEAN.md). For separate signed arithmetic, see [the negative tail](NEGATIVE-TAIL.md) and [optional wide coefficients](WIDE-COEFFICIENTS.md). The [complete replay instructions](../CHECKS.md) distinguish these checks from the reference computations.

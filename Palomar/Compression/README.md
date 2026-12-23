# Uniform compression at every node of a binary tree

[QRS paper](../../docs/palomar/QRS-REPRESENTATION.md) · [Shared Challenge](../../Challenge.lean) · [Proofs for this part](Solution.lean) · [Comparator](../../comparator.json) · [Metadata](../../formalization.yaml)

The final target of the QRS comparison formalizes the **bounded binary reports** entry in the
[QRS verification supplement](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/qrs/attachments/VERIFICATION.md#error-propagation).
The [public development of 15 December 2026](https://github.com/ChanTinPing/QRS/blob/e3a21c59f07c6683a72cd44319a7de598ff9e266/lean/lean-4.34.1/Response/QRS/Transfer/SparseReport.lean)
already contained this result. It has no separate theorem number in the main
paper. This [proof module](Solution.lean) imports its Lean 4.37.1 port.

## What the theorem says

`Response.QRS.PaidPath.Dyadic.tuned_compressor` concerns finite messages
whose entries are joint masses of a record and a hidden bit. At a fork, the
two child messages are combined independently using nonnegative gate
weights. Selection uses a single normalizer over **all** pairs of records.
The observer draws one root record in proportion to its selected mass,
then takes independent posterior draws conditional on that same record.
Rechoosing a record before every draw
would give a different experiment.

For any natural numbers \(d,R\), one rule applied after every leaf and gate
bounds the number of output records by
\(2(d+3)(4(R+d+1)+2)+1\). This bound holds on every subtree, even without
validity. When the exact leaves have total mass one and every exact fork
has positive retained mass, the rule preserves the prior exactly. For a
tree with \(N\) nodes it changes the law of each ordered tuple of 1 through
\(R+1\) draws by at most \(N2^{-d}\) in total variation. The sum over
records is inside the absolute value, so the claim compares the observable
laws, without requiring a common record space. A zero-mass record contributes
zero. There is no common positive lower bound on gate retention.

## Why this comparison matters

For readers studying conditional experiments, a small error in absolute
mass before conditioning can grow when a rare event is selected. The
[proof](../../lean/lean-4.34.1/Response/QRS/Transfer/SparseReport.lean)
uses finite positive moment matching on dyadic pieces and controls the
error relative to retained mass. The
[tree argument](../../lean/lean-4.34.1/Response/QRS/Transfer/PaidTree.lean)
then adds the errors from the nodes. The last step takes the dyadic depth
to be \(d+2\) and the matching order to be \(4(R+d+1)\).

[Bayer and Teichmann, Corollary 2](https://arxiv.org/abs/math/0502473v2)
gives the general finite positive matching principle for integrable
features. Here the input is finite. The uniform bound after repeated
selection requires the extra estimates above. The theorem gives existence
only. It gives no running time, no general-alphabet compression theorem
and no infinite-tree limit. The [metadata](../../formalization.yaml) records
the sources, AI assistance and review scope.

# Threshold and sampling-model checks on Lean 4.37.1

The [checked proof sources](https://github.com/ChanTinPing/QRS/tree/20946e2e7637e8a01e5b4b2ff6874e5f462d85c3/lean/lean-4.34.1/proofs/sat3)
are from `20946e2e7637e8a01e5b4b2ff6874e5f462d85c3`. The root Lake build
on Windows used Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
It reused build products during the port. All 2,770 paths chosen by the
[source map](../../SOURCE-ROOTS.tsv) matched the Git blobs in that commit
and the SHA-256 values in a freshly verified export index. The build
produced the public, server and private Lean objects and both IR files
for each of those modules.

The [axiom reports](model-audit.txt) contain nine checks of seven distinct
threshold and sampling declarations. The two modules each check the
strict threshold and its floor version. The file also records the separate
row 79 comparison of 2,496 signed integers. Each report lists only
`propext`, `Classical.choice` and `Quot.sound`. The log extract omits Lake
prefixes and joins wrapped lines.

| Module | Evidence |
| --- | --- |
| [SATReverseThresholdActual](../../SATReverseThresholdActual.lean) | Open numerical bracket, both strict sides of the threshold, floor and counting versions |
| [SATReleaseModelAudit](../../SATReleaseModelAudit.lean) | Proper-clause models with and without replacement, bracket and both threshold checks |
| [NorthSameRow](../../inputs/packed/NorthSameRow.lean) | Exact agreement with the independently reproduced matrix row |

Run from the repository root to check these modules at the indicated revision.

```sh
lake exe cache get
lake build +SATReverseThresholdActual +SATReleaseModelAudit +NorthSameRow
```

See the [reproduction guide](../../README.md#independent-reproduction-and-strict-replay)
for the certificate and standalone replay commands. The two Palomar
statements have their own [comparison record](../../../../../../docs/palomar/ACCEPTANCE.md).
This page covers the underlying proof and model audit only.

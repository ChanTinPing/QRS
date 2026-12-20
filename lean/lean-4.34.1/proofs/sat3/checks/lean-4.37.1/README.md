# Lean 4.37.1 verification

This replay verified all 2,770 source-matched modules on Lean 4.37.1 (revision
`6be762c4573d467cf3159beda61a8e74cc269a36`) and Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. It resumed from hash-validated
objects; it was not a new empty-directory build.

Both byte-original entrypoints, `SATReverseThresholdActual` and
`SATReleaseModelAudit`, passed separate strict source elaboration and
LeanChecker kernel replay. [Nine axiom checks](AXIOMS.txt) report only
`propext`, `Classical.choice` and `Quot.sound`.
[Module inventory](NATIVE-SAT-OBJECTS.tsv) records the source, compiled object
and dependency fingerprints.

The three paper attachment sources also ran on the pinned toolchain:
`OrbitReplay` verified 72 selected cases and 72 invariant checks;
`FaceReplay` verified 110 sweeps and the three final scaled integer scores
`-1105148`, `-30954381` and `-1890981`; `FaceTailReplay` verified `1924557`
and `3458659` at scale `10^-12`.

See [the replay instructions](../../README.md) to build from an empty object
directory. The original theorem statements and paper are unchanged.

# Long-range spin glasses in Lean 4

[Manuscript](../../../../papers/spin-glass/README.md) · [Verification appendix](../../../../papers/spin-glass/attachments/VERIFICATION.md) · [Lean entry point](SpinGlass.lean) · [Shared verifier](../README.md) · [Clean build](checks/windows-2026-12-17/README.md)

The entry point imports three branches. [IndependentWeights](IndependentWeights.lean) proves uniform order with an independent random prior. [LocalSeparation](LocalSeparation.lean) proves that opposite exteriors almost surely fail to agree on all local tests. [Oscillation](Oscillation.lean) fixes the exterior and the origin and proves oscillation along a deterministic exhaustion. All three use the same Gaussian model.

From `lean/lean-4.34.1/`, use Python 3.10 or later to check the [source hashes](IMPORT-OBJECTS.tsv) and imports.

```sh
python3 proofs/verify.py spin-glass --plan-only
```

For the proof check, use the pinned [Lean toolchain](../../lean-toolchain) and [Mathlib revision](../../lakefile.toml). With elan and Git installed, run the following from the same directory.

```sh
lake update
lake exe cache get
python3 proofs/verify.py spin-glass -j 2
```

Use `-j 1` to compile serially. With an existing pinned package tree, skip the Lake commands and add `--packages /path/to/.lake/packages` to the verifier. Add `--rev HEAD` in a Git checkout to read the committed sources.

The expected graph has **43 source modules** including the import file. The [warning manifest](UPSTREAM-WARNING-OBJECTS.tsv) is empty. Each run builds the project modules in a fresh directory. A separate Lean process imports `SpinGlass` and checks the axioms of every theorem in the graph. It also prints the types and axioms of twelve selected results and six named probability-measure instances. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Start with [`SpinChain.two_regimes`](Phase.lean) for the high- and low-temperature comparison and [`OriginSection.fixed_site`](Oscillation.lean) for the almost sure conclusion. The [verification appendix](../../../../papers/spin-glass/attachments/VERIFICATION.md) explains their quantifiers and the scope of the formalization.

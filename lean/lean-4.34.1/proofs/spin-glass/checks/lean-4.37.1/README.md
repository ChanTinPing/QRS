# Long-range spin-glass cold replay on Lean 4.37.1

The published verifier rebuilt the complete 211-module source closure in an empty project artifact directory under Lean 4.37.1 (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`). The source lock fixes the bytes checked in that run. The replay output includes the named statements and axiom checks, with local temporary build paths omitted. [Pinned dependencies](PACKAGE-PINS.tsv) · [Replay output](cold-replay.log) · [Published source lock](https://github.com/ChanTinPing/QRS/blob/3e0c45275f16e3b82d89f95e35beab48cadb754e/lean/lean-4.34.1/proofs/spin-glass/IMPORT-OBJECTS.tsv)

- 211 modules checked, with zero warning exceptions.
- 2,992 theorem declarations audited, including all 186 named endpoints; only `propext`, `Classical.choice` and `Quot.sound`.
- Separate Lean kernel replay matched 3,708 local declarations. Its SHA-256 report is `226e750b076d6732e8ed27ae21d3b955404035843bb36fb7079e5b7e0a846871`.

To rerun this receipt, work from `lean/lean-4.34.1` at the published source revision and prepare the pinned Mathlib cache. [Published source revision](https://github.com/ChanTinPing/QRS/tree/3e0c45275f16e3b82d89f95e35beab48cadb754e/lean/lean-4.34.1)

```sh
python3 proofs/verify.py spin-glass --rev HEAD --plan-only
python3 proofs/verify.py spin-glass --rev HEAD -j 1
```

The historical Windows records remain separate.

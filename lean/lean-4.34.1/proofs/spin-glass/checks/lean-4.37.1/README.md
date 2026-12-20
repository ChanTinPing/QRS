# Long-range spin-glass cold replay on Lean 4.37.1

The published verifier rebuilt the complete 211-module source closure in an empty project artifact directory under Lean 4.37.1 (compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`) and [pinned Mathlib and dependencies](PACKAGE-PINS.tsv). The [replay output](cold-replay.log) contains the named statements and axiom checks. [The source lock](../../IMPORT-OBJECTS.tsv) fixes the exact source bytes. The local temporary build path is omitted from the output.

- 211 modules checked, with zero warning exceptions.
- 2,992 theorem declarations audited, including all 186 named endpoints; only `propext`, `Classical.choice` and `Quot.sound`.
- Separate Lean kernel replay matched 3,708 local declarations. Its SHA-256 report is `226e750b076d6732e8ed27ae21d3b955404035843bb36fb7079e5b7e0a846871`.

From `lean/lean-4.34.1`, with the pinned Mathlib cache prepared:

```sh
python3 proofs/verify.py spin-glass --rev HEAD --plan-only
python3 proofs/verify.py spin-glass --rev HEAD -j 1
```

The historical Windows records remain separate.

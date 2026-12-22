# Random regular graph colouring: replay

[Lean 4.37.1 replay and axiom receipt](checks/lean-4.37.1/README.md).

[Manuscript](../../../../papers/regular/README.md) · [Lean endpoint](DotRegularActualFinal.lean) · [Shared verifier](../README.md)

The sample space is the uniform simple labelled regular graph. The degree stays fixed as the graph order tends to infinity through values for which the degree times the order is even. The first theorem gives the four locator/sign cases for all sufficiently large fixed colour counts; the second gives the integer chromatic number with high probability for all sufficiently large fixed degrees.

- `Response.Regular.DotOuter.regular_sides_actual`
- `Response.Regular.DotOuter.regular_chromatic_actual`

From `lean/lean-4.34.1/`, check the exact sources and their import graph, then run the independent Lean build:

```sh
python3 proofs/verify.py regular --plan-only
python3 proofs/verify.py regular -j 1
```

The current plan covers **917 source modules** and **29 exact inherited warning exceptions**. The independently compiled audit is always strict. Add `--rev HEAD` to check only committed sources. The linked published receipt records an earlier snapshot. [Import manifest](IMPORT-OBJECTS.tsv) · [Warning manifest](UPSTREAM-WARNING-OBJECTS.tsv)

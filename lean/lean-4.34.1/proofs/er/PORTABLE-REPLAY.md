# Erdős–Rényi colouring: replay

[Lean 4.37.1 replay and axiom receipt](checks/lean-4.37.1/README.md).

[Manuscript](../../../../papers/er/README.md) · [Lean endpoint](ERThreshold.lean) · [Shared verifier](../README.md)

The theorem concerns sufficiently large **fixed** colour counts. It gives the two strict sides of the threshold in both random-graph models and the large-density location statement. It does not settle three colours or colour counts growing with graph order.

- `Response.ERLower.WordKernel.er_threshold_location`

From `lean/lean-4.34.1/`, check the exact sources and their import graph, then run the independent Lean build:

```sh
python3 proofs/verify.py er --plan-only
python3 proofs/verify.py er -j 1
```

Expected: **911 source modules**, including **369 inherited files** whose warnings are permitted only for the listed exact bytes. See the [import manifest](IMPORT-OBJECTS.tsv) and [warning manifest](UPSTREAM-WARNING-OBJECTS.tsv). The separately compiled audit is always strict. Add `--rev HEAD` to check only committed sources instead of the files of the export.

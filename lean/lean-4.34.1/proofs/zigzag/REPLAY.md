# Zigzag fluctuations: replay

[Lean 4.37.1 official cold replay and facade check](checks/lean-4.37.1/README.md).

[Manuscript](../../../../papers/zigzag/README.md) · [Lean endpoint](ZigzagConjecture10.lean) · [Shared verifier](../README.md)

For the uniform labelled simple graph, equivalently $G(n,1/2)$, the median concentration window and anti-concentration bound hold along the full sequence of graph orders. These are exponent statements, not a normal limit law or an exact logarithmic correction. See the [formal model](../../Response/Zigzag/Model.lean).

- `Response.Zigzag.conjecture10`
- `Response.Zigzag.zigzag_upper`
- `Response.Zigzag.zigzag_lower`

From `lean/lean-4.34.1/`, check the exact sources and their import graph, then run the independent Lean build:

```sh
python3 proofs/verify.py zigzag --plan-only
python3 proofs/verify.py zigzag -j 1
```

Expected: **734 source modules**, including **143 inherited files** whose warnings are permitted only for the listed exact bytes. See the [import manifest](IMPORT-OBJECTS.tsv) and [warning manifest](UPSTREAM-WARNING-OBJECTS.tsv). The separately compiled audit is always strict. Add `--rev HEAD` to check only committed sources instead of the files of the export.

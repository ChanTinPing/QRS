# Zigzag cold replay on Lean 4.37.1

The [official cold replay](OFFICIAL-REPLAY.log) compiled all 734 pinned source modules and then audited 7,252 theorems from 733 modules. The three original endpoint declarations `conjecture10`, `zigzag_upper` and `zigzag_lower` depend only on `propext`, `Classical.choice` and `Quot.sound`. A separate strict run also accepted the [Response.Zigzag facade](FACADE-REPLAY.log).

- Lean 4.37.1, compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
- The existing 143 source-scoped warning paths are unchanged.
- [Source and object inventory](OFFICIAL-SOURCES-AND-OBJECTS.tsv); [summary](SUMMARY.json).

To rerun this receipt, prepare the pinned dependencies and run `python3 proofs/verify.py zigzag --rev HEAD -j 1` from `lean/lean-4.34.1` at the published revision. [Published source revision](https://github.com/ChanTinPing/QRS/tree/c42650a5a68f6edcb79d3fddd2383b4b42b34f58/lean/lean-4.34.1)

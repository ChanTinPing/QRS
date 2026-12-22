# Regular-graph colouring cold replay on Lean 4.37.1

The [official replay](OFFICIAL-REPLAY.log) compiled 917 pinned source modules from an empty project object directory. The independent audit checked 6,628 theorem declarations from 916 theorem-bearing modules. Both original endpoints, `regular_sides_actual` and `regular_chromatic_actual`, depend only on `propext`, `Classical.choice` and `Quot.sound`. The 759 existing exact-source warning paths are unchanged.

The source and object hashes record the run. All 82 shared source paths have the same bytes as the accepted ER replay. To rerun this receipt, use `LEAN_ABORT_ON_PANIC=1 python3 proofs/verify.py regular --rev HEAD -j 2` from `lean/lean-4.34.1` at the published revision with the pinned Mathlib cache. [Source and object hashes](SOURCES-AND-OBJECTS.tsv) · [Published source revision](https://github.com/ChanTinPing/QRS/tree/83857c2fc31f3f4611ceb09ce36ffa9ecdd67771/lean/lean-4.34.1)

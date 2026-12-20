# ER colouring Lean 4.37.1 replay
- Outcome: exit 0, exact 911-module source closure, strict independent audit of 8,392 theorem declarations; only `propext`, `Classical.choice`, and `Quot.sound`.
- Named endpoint: `Response.ERLower.WordKernel.er_threshold_location`, unchanged public theorem and statement source (SHA-256 a8b342709aa7f7aaa36c35e1306fc57f6db8463b2261f0c52837a63b5dbd782f). This is the large fixed-colour threshold and location statement, not a new three-colour result.
- Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`; Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`; all eight additional package commits checked against Mathlib's lock.
- Exact ER import manifest Git blob `1ef47e4fef04d864b54185ddbf3f4e31d9a9cc4f`; warning manifest Git blob `599f4998159849ed681bb5301fe68be955d629d1`. Existing 369 warning-exemption paths only; no exemption list was enlarged.
- Started with an empty project-object directory, then switched exact source snapshots at safe completed-module boundaries to reconcile two shared proof-body files. Reused 171 recursively unaffected objects from the first checked prefix and 61 from the second. The remaining 679 modules were freshly compiled on the final snapshot. No object used by the verified result came from a development build or an interrupted module. Reused object SHA-256 hashes were checked both before and after rebuilding. The separate original endpoint, theorem-axiom audit, and all 911 effective project objects are pinned in [the exact-object receipt](EXACT-REPLAY-RECEIPT.json).
- The two alignment changes by final Git blob are `Response/Regular/Missing.lean` `9909db77bd26f6eccaceea2b9a7f500ca2e3bcb3` and `Response/SATGraph/Bulk.lean` `10962912666e5efee866bbc645ba557f6ea2f1ae`. All 721 modules in Missing's affected cone were recompiled after its change; no object in Bulk's affected cone was reused from before its change.
- Accepted result uses `LEAN_ABORT_ON_PANIC=1` in the resumed builds, and the raw execution output of the original prefix and both exact resumed builds was checked for runtime panic/fatal signatures. No such diagnostic was found.
- For a wholly fresh verification, use the repository entry point from the pinned Lean project with pinned Mathlib objects: `LEAN_ABORT_ON_PANIC=1 python3 proofs/verify.py er -j 1`. The original inherited-warning list applies only to exact listed source bytes; the final audit is strict.
- Raw final log SHA-256: `fbd6b07cf8d211a989a723881efa33bfd36b5580a6a3778afdc69c8c29d31cac`; attached sanitized log SHA-256: `511afdaf4d9917d2003d3dc0fbd866a33642664a09efce6803adcb5843d6d9d2` (workspace paths and trailing log whitespace normalized).

The three public facades, `Response.ER`, `Response.ERLower` and
`Response.ER.Overlap`, also passed a strict fresh import and axiom checks.
The [425-module facade inventory](ER-FACADE-OBJECTS.tsv) records 64 new
compiled objects and 361 exact objects reused from the formal proof.

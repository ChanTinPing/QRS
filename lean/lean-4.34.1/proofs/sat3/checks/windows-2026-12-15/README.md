# Random 3-SAT replay on Windows

The export at `02337891f9eb9a8113cd5df3628df7ec6ad00840` failed during source preparation on Windows and during strict compilation of `SATReverseVariationAccounting`. The verified revision is `ef9f204e3788cc1b8b7625f7d632cc91dfd3c14d`. The fixes preserved source bytes on checkout, restored LF in generated temporary files, removed an unavailable and unused namespace from one `open` command and updated that module’s frozen blob. The imports, theorem statements and proof bodies are unchanged.

Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`) with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` checked all 2,745 modules. The [replay instructions](../../README.md) describe the serial reproduction. This run used a local parallel scheduler for dependency-ready modules with the same per-module Lean flags and endpoint checks. All project objects came from this run. After an allocation failure the scheduler validated 1,555 completed modules against source hashes, ordered imports and object hashes, then built the remaining 1,190. A final pass rechecked the complete source index and all object hashes.

- [Module receipts](verified.tsv) record the SHA-256 of each source and object and elapsed seconds for its successful build. The rows respect dependencies. Parallel times overlap and object hashes describe this local build.
- [Endpoint output](endpoints.txt) records the nine axiom reports. The threshold and floor theorems are each queried twice.
- [Independent import](import.txt) records a fresh Lean process importing `SATReleaseModelAudit` and checking the types and axioms of all seven distinct theorems. Only `propext`, `Classical.choice` and `Quot.sound` occur.

The strict threshold covers both original clause models. The equality case is outside these statements.

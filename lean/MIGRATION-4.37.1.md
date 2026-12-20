# Lean 4.37.1 migration (work in progress)

Both Lake environments resolve Lean 4.37.1 and the exact Mathlib 4.37.1 package set. [QRS theory](lean-4.34.1/proofs/qrs-4.37.1/README.md) passed a clean 80-module project replay and an audit of all 1,019 theory theorems.

[The sum-free endpoint](lean-4.34.1/proofs/sumfree-4.37.1/README.md) passed its Lake build and axiom audit. The [hypercube endpoint and facade](lean-4.34.1/proofs/cube-4.37.1/README.md) also passed their Lake build and axiom checks. The [long-range spin-glass release](lean-4.34.1/proofs/spin-glass/checks/lean-4.37.1/README.md) passed all 211 modules, its axiom audit, and a separate kernel replay. [Zigzag](lean-4.34.1/proofs/zigzag/checks/lean-4.37.1/README.md) passed the 734-module cold replay, audit, and a separate facade check. The remaining application replays are still being migrated. Their older receipts are historical, and this branch is not a complete Palomar submission.

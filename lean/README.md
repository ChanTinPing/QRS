# Lean projects

[All papers](../papers/README.md) · [Verification guide](../VERIFICATION.md)

| Project | What it checks | Where to start |
|---|---|---|
| [Lean 4.19.0](lean-4.19.0/lean-toolchain) | JSP-960, the random triangle-removal process | [Base replay](lean-4.19.0/README.md) for codegrees and samples; [four-cycle continuation](lean-4.19.0/Continuation/README.md) for whole-graph separation |
| [Lean 4.34.1](lean-4.34.1/lean-toolchain) | The shared project for QRS and the other seven papers | [Lake configuration](lean-4.34.1/lakefile.toml) and [build commands](../VERIFICATION.md#reproduction) |

Use each project with its own pinned Mathlib and build directories. The proof sources for [ER](lean-4.34.1/proofs/er/PORTABLE-REPLAY.md), [regular graphs](lean-4.34.1/proofs/regular/REPLAY.md) and [Zigzag](lean-4.34.1/proofs/zigzag/REPLAY.md) are included. For these three papers, follow the [separate replay commands](../VERIFICATION.md#graph-colouring-replays) after downloading the complete project. Their earlier research checks do not replace a fresh build of the export. See the [coverage table](../VERIFICATION.md#coverage) for details.

[Both strict sides of the original 3-SAT threshold](../VERIFICATION.md#random-3-sat) have passed an end-to-end check. The [threshold proof, exact certificate inputs and replay instructions](lean-4.34.1/proofs/sat3/README.md) are included. The [coverage table](../VERIFICATION.md#coverage) distinguishes already checked theorem endpoints from fresh replay of the complete export.

For [long-range spin glasses](../papers/spin-glass/README.md), [SpinGlass](lean-4.34.1/proofs/spin-glass/SpinGlass.lean) imports all results in one module. The [theorem guide](../papers/spin-glass/attachments/VERIFICATION.md) covers all five theorems, the lemma, both corollaries and both appendices. See the [replay commands](lean-4.34.1/proofs/spin-glass/REPLAY.md) and [records of the two clean builds and kernel checks](lean-4.34.1/proofs/spin-glass/checks/windows-2026-12-17-full/README.md).

# Full spin-glass verification on Windows

[Theorem guide](../../../../../../papers/spin-glass/attachments/VERIFICATION.md) · [Formula index](../../../../../../papers/spin-glass/attachments/FORMALIZATION.md) · [Replay commands](../../REPLAY.md) · [Source revision](https://github.com/ChanTinPing/QRS/commit/5bcda5c1e210a50798cb176492a592c8c47a4fcc)

On 17 December 2026 the verifier rebuilt all 211 mathematical modules twice from the same revision. Each run used its own empty build directory and completed compilation, independent import, axiom audit and Lean kernel replay with exit code zero. Neither run allowed warning exceptions. [Verifier from that revision](https://github.com/ChanTinPing/QRS/blob/5bcda5c1e210a50798cb176492a592c8c47a4fcc/lean/lean-4.34.1/proofs/verify.py) · [Revision 5bcda5c1](https://github.com/ChanTinPing/QRS/commit/5bcda5c1e210a50798cb176492a592c8c47a4fcc)

| Source | Verifier options | Wall time | Kernel log |
|---|---|---:|---|
| Committed Git objects | `--rev HEAD -j 3` | 1,218.63 s | [HEAD](kernel-HEAD.txt) |
| Unpacked Git archive of the proof and verifier | `--rev EXPORT -j 2` | 1,652.02 s | [EXPORT](kernel-EXPORT.txt) |

The source and compiled object hashes matched for every module. Both runs generated identical audit source, type and axiom output, and sorted declaration inventories. The kernel logs agree after removing elapsed times.

| Check | Result |
|---|---|
| [Files rebuilt](verified.tsv) | 211 modules. [SpinGlass](../../SpinGlass.lean) contains imports only. |
| [Imported declarations](declarations.tsv) | 3,685 distinct local names from 210 modules. Of these, 2,971 are theorem declarations from 209 modules, including Lean-generated lemmas. [FVCompareSpec](../../FVCompareSpec.lean) defines the comparison predicate. |
| [Types and axioms](import.txt) | All 186 selected results are local theorems. Across all local declarations the only axioms observed were `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel replay | 3,726 records. The 41 repeated theorem records had identical types and proofs. All 3,685 unique names and their theorem flags matched the independent import. |

The source manifest pins the 211 proof files. The verifier separately pins the replay driver. The machine ran Lean 4.34.1, x86_64 Windows, commit `5045d0056413266e57c625dcd7c365b10e377c52`. The nine external checkouts were clean. Mathlib and its eight dependencies matched the locked revisions. The runs used the same prebuilt external objects and Lean kernel. The object hashes describe these local builds. [Historical source manifest](https://github.com/ChanTinPing/QRS/blob/5bcda5c1e210a50798cb176492a592c8c47a4fcc/lean/lean-4.34.1/proofs/spin-glass/IMPORT-OBJECTS.tsv) · [Historical replay driver](https://github.com/ChanTinPing/QRS/blob/5bcda5c1e210a50798cb176492a592c8c47a4fcc/lean/lean-4.34.1/proofs/SpinGlassReplay.lean) · [External checkouts](dependencies.tsv) · [Mathlib's historical lock](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/lake-manifest.json)

## Reading the records

- [verified.tsv](verified.tsv) gives the SHA-256 hashes of the source and compiled object for each module, sorted by module name.
- [import.txt](import.txt) contains the audit summary and Lean's output for each named result, starting with the main paper statements. Its SHA-256 is `9de01d29bfe5767520af4121c336a75306cc3dbe32b522e28490a57b623d16f2`.
- [declarations.tsv](declarations.tsv) contains the sorted inventory. Each line starts with `T` for a theorem or `C` for another declaration, followed by a tab and its Lean name. There is no header. The SHA-256 is `f02bc8ece02d22a375b1a6081c0e8bfc576b64bc86dc7290752e0f57c509d608`.
- The [first Gaussian-chain build](../windows-2026-12-17/README.md) is an earlier 43-module snapshot. The full proof above includes arbitrary Borel priors, the unperturbed hierarchical model, finite-variance disorder, the Gibbs limits, the conditional site result and both appendices.

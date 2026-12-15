# Strict replay of the whole-graph comparison

On 15 December 2026 the pinned Windows run completed **7,485 of 7,485 project modules** with Lean 4.19.0. All three endpoints and both identifications were checked in fresh imports. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Complete run

| Record | What it shows |
| --- | --- |
| [Environment](windows-complete/environment.json) | Compiler, public dependencies and their fingerprint, source manifest and replay implementation |
| [Module receipts](windows-complete/verified.tsv) | Source, ordered dependency fingerprint and object hash for every module |
| [Thin-path declarations](windows-complete/thin-path.txt) | Axiom lists for all 31 declarations printed by the final project module |
| [Three terminal declarations](windows-complete/axioms.txt) | Types and axiom lists from the final import |
| [Five-theorem audit](windows-complete/endpoints.txt) | Provider modules and axiom sets, including the deletion law and graph statistic |
| [Kernel replay](windows-complete/kernel.txt) | Separate check of safe declarations in the project and the two supplementary modules |
| [Input hashes](windows-complete/inputs.sha256) | SHA-256 hashes of the manifests, verification code and supplementary proofs, relative to the continuation directory |

Checked 59933 safe declarations (134 duplicate theorem proofs). Lean skipped 23520 unsafe or partial declarations. Kernel replay took 579.3 seconds.

The kernel pass used the same pinned Lean kernel and public libraries as the build. It rechecked the project's safe declarations from the compiled objects. The repository includes source and receipts. To reproduce the checks, follow the [replay instructions](../README.md) and run both audits on the same output directory. The hashes alone cannot establish that a proof is correct.

## Earlier checkpoint

The [Linux recovery log](linux-first-error/README.md) documents a failed intermediate build. It is not the procedure for checking the final sources.

The [snapshot](verified.tsv) contains **3,497 of 7,485** checked module receipts in dependency order. This historical checkpoint predates the final source repairs and audit. Use the complete run above to check the final sources.

Each row records the exact source SHA-256, ordered dependency fingerprint and emitted object SHA-256. The local receipt checker rehashed the source closure, all recorded objects and their import chains for this snapshot. The table documents a run and cannot independently certify the omitted compiled objects. To run Lean again from the project sources follow the [replay instructions](../README.md).

The [environment](environment.json) records the compiler, dependency inputs, public object fingerprint, module manifest and driver hashes. The package entries give the Git revision, compressed archive SHA-256, Lean source file count and hash of the source digest map. The official Lean 4.19.0 Windows ZIP had SHA-256 `2c197a74b6d9c4d46363e34e06591165ed848237ba66de849f8b8d5539eb3895`. One coordinator ran up to six independent workers with `--threads=1 -DwarningAsError=true`, rechecking receipts before reuse after each restart.

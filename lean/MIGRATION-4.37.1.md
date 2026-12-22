# Lean 4.37.1 migration

Use the [statement index](../docs/palomar/README.md) and [acceptance records](../docs/palomar/ACCEPTANCE.md) for this module edition. The root Lake project provides one comparison for each of the nine papers. The two standalone projects retain their historical directory names.

## What the source totals count

The [handoff](https://github.com/ChanTinPing/QRS/blob/6bd08589d6c1d920ab57bfbcfa70dd90d13fef5d/handoff/README.md)
contained two Git bundles. The issue-34 bundle supplied the root project.
The triangle bundle supplied earlier repairs to the deletion process.
These counts refer to physical `.lean` files in the module edition. Files
used by several theorems appear once. Separate copies of the same module
name each count as a file.

| Source group | Files | How to check it |
| --- | ---: | --- |
| Triangle removal proofs | 7,839 | [Base proof roots](lean-4.19.0/README.md) and [continuation manifest](lean-4.19.0/Continuation/MODULES.tsv) |
| Triangle removal model identifications | 2 | [Uniform law](lean-4.19.0/Continuation/UniformDeletionLaw.lean) and [normalization](lean-4.19.0/Continuation/JSP960EndpointNormalization.lean) |
| Triangle removal verification tools | 2 | [Worker and kernel checks](lean-4.19.0/Continuation/TOOLCHAIN-4.37.1.md) |
| Shared Response library and umbrella import | 2,185 | [Standalone build and audits](../VERIFICATION.md#main-project-and-qrs) |
| Shared-library audit, theory audit and spin-glass kernel driver | 3 | [Shared audit](lean-4.34.1/Audit.lean), [theory audit](lean-4.34.1/proofs/qrs-4.37.1/AuditTheory.lean) and [kernel driver](lean-4.34.1/proofs/SpinGlassReplay.lean) |
| Additional colouring proofs | 1,244 | [ER, regular and Zigzag source locks](lean-4.34.1/proofs/README.md) cover 542, 114 and 588 further files respectively |
| Spin-glass proofs | 211 | [Full replay](lean-4.34.1/proofs/spin-glass/REPLAY.md) |
| SAT-specific proofs and certificates | 2,118 | [Source roots](lean-4.34.1/proofs/sat3/SOURCE-ROOTS.tsv) select 1,493 proof files and 625 generated certificates, plus 652 files from the shared library |
| SAT generator inputs and row checks | 11 | [Replay guide](lean-4.34.1/proofs/sat3/README.md) includes eight copies of generator inputs, one elaborator template and two row-check files |
| SAT arithmetic attachments | 3 | [Orbit, face and tail checks](../papers/sat3/attachments/CHECKS.md) |
| Palomar statements and solutions | 27 | [Nine Challenge/Solution pairs](../docs/palomar/README.md), five supporting proof modules and four statement modules |
| **Total** | **13,645** | [Repository-wide scan](../scripts/check_lean_sources.py) |

The 3,618-module base proof and 7,485-module continuation share most of
the base proof. Together they use 7,563 distinct triangle module names.
The two directories also contain 268 other names and eight alternate
copies. The continuation selects a provider for each overlap. Always
compare proof inventories by source path and revision before adding
counts. A source-header check alone does not establish that a file
compiled or that a theorem passed Comparator.

## Before the module port

Both standalone Lake environments first moved to Lean 4.37.1 and the corresponding Mathlib release. The [earlier theory replay](lean-4.34.1/proofs/qrs-4.37.1/QRS-COLD-REPLAY.md) compiled 80 modules and audited 1,019 declarations by namespace. The [current audit](lean-4.34.1/proofs/qrs-4.37.1/README.md) selects declarations by defining module.

[The sum-free endpoint](lean-4.34.1/proofs/sumfree-4.37.1/README.md) passed its Lake build and axiom audit. The [hypercube endpoint and facade](lean-4.34.1/proofs/cube-4.37.1/README.md) also passed their Lake build and axiom checks. The [long-range spin-glass release](lean-4.34.1/proofs/spin-glass/checks/lean-4.37.1/README.md) passed all 211 modules, its axiom audit, and a separate kernel replay. [Zigzag](lean-4.34.1/proofs/zigzag/checks/lean-4.37.1/README.md) passed the 734-module cold replay, audit, and a separate facade check. [ER colouring](lean-4.34.1/proofs/er/checks/lean-4.37.1/README.md) and [regular-graph colouring](lean-4.34.1/proofs/regular/checks/lean-4.37.1/README.md) passed their exact-source builds and axiom audits on the same shared proof bytes. For triangle removal, the [first base root](lean-4.19.0/checks/lean-4.37.1-first-root/README.md) passed. Those reports covered earlier revisions. Use the current records above for the other base roots, whole-graph continuation, 3-SAT and all Palomar comparisons.

# Triangle removal · Lean 4.19

[Manuscript](../../papers/triangle-removal/README.md) · [Collection](../../README.md)

This is the Lean 4.19.0 project. It preserves the flat module names and pinned dependencies of the original development. Run the following in this directory on a machine with Lean via elan, Git and Python 3.10+.

```sh
python replay.py --plan
lake update
lake exe cache get
lake env python replay.py
```

The first command only counts the import closure. The last one compiles it serially into a fresh temporary directory and checks the named declarations for unexpected axioms. To run just the maximum-codegree proof, append `--root BookJointSurvivalUniformDeletionTheorem` to that last command. The full run involves thousands of modules. The script discards its temporary objects on exit.

[Lean 4.37.1 maximum-codegree replay](checks/lean-4.37.1-first-root/README.md): the first base root passed. This does not replace historical receipts for the remaining roots.

## Whole-graph comparison

The [separate continuation](Continuation/README.md) contains a pinned source selection and replay instructions for the $8/3$ coefficient and both total-variation statements. Its 7,485 project modules include 5,003 files from the base directory. Eight module names have different sources in the two developments. Use the supplied manifest to select the right ones. All 7,485 modules passed strict replay. The [five-theorem audit and separate kernel replay](Continuation/checks/README.md) include the uniform deletion law and the normalization of the graph statistic.

## Coverage in the original verification records

| Observable | Recorded scope |
|---|---|
| [Largest common neighbourhood](Sources/BookJointSurvivalUniformDeletionTheorem.lean) | Convergence in probability to 2 after division by $\log n/\log\log n$ under uniform deletion |
| [Critical sample](Sources/CriticalQueryActualLateNativeCriticalSignedComplete.lean) | The sample keeps its internal labels. Host identities are hidden. The comparison uses the observed edge density and conditions on triangle-freeness. |
| [Deterministic size](Sources/CriticalQueryActualLateNativeCriticalNominalSignedComplete.lean) | $\lfloor\sqrt{2n}+t n^{1/3}\rfloor_+$ for each fixed real $t$ |
| [Growing sample and predetermined masks](Sources/JSP960CriticalGrowingWindowEndpoints.lean) | All integer sizes through $\lfloor\sqrt{2n}+n^{1/3+1/10240}/8\rfloor$ |
| [Separation with a known host](Sources/JSP960SupercriticalQueryContrastEndpoints.lean) | Multiplier 3.7 and each fixed multiplier strictly above 4 |

These entries identify prior checks and exclude wider sample extensions. The separation test *given a host* concerns a different experiment from the unconditional full-graph comparison verified in the continuation.

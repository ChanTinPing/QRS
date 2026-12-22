# Triangle removal · Lean 4.37.1

[Manuscript](../../papers/triangle-removal/README.md) · [Collection](../../README.md)

The directory name preserves historical links. Use the [repository project](../../docs/palomar/README.md) for the three statement families. [Whole graph](../../Palomar/TriangleWhole/README.md), [sampled graphs](../../Palomar/TriangleSampling/README.md) and [maximum codegree](../../Palomar/Triangle/README.md) share [one comparison for the paper](../../Palomar/Triangle/comparator.json).

The independent base replay below has five proof roots. The sample proofs use the fork-decoding lemma and the associated import from the continuation, bringing the base closure to 3,618 modules. Run these commands in this directory with elan, Git and Python 3.10+.

```sh
python replay.py --plan
lake exe cache get
lake env python replay.py
```

The first command only counts the import closure. The last one compiles it serially into a fresh temporary directory and checks the named declarations for unexpected axioms. To run just the maximum-codegree proof, append `--root BookJointSurvivalUniformDeletionTheorem` to that last command. The full run involves thousands of modules. The script discards its temporary objects on exit.

The [earlier Lean 4.37.1 codegree replay](checks/lean-4.37.1-first-root/README.md) predates the module headers. See the [current records](../../docs/palomar/ACCEPTANCE.md) for this edition.

## Whole-graph comparison

The [separate continuation](Continuation/README.md) contains a pinned source selection and replay instructions for the $8/3$ coefficient and both total-variation statements. Its 7,485 project modules include 5,003 files from the base directory. Eight module names have files in both source directories. Use the supplied manifest to select the right ones. The earlier 7,485-module strict replay used Lean 4.19.0. The [five-theorem audit and separate kernel replay](Continuation/checks/README.md) include the uniform deletion law and the normalization of the graph statistic.

## Coverage in the original verification records

| Observable | Recorded scope |
|---|---|
| [Largest common neighbourhood](Sources/BookJointSurvivalUniformDeletionTheorem.lean) | Convergence in probability to 2 after division by $\log n/\log\log n$ under uniform deletion |
| [Critical sample](Sources/CriticalQueryActualLateNativeCriticalSignedComplete.lean) | The sample keeps its internal labels. Host identities are hidden. The comparison uses the observed edge density and conditions on triangle-freeness. |
| [Deterministic size](Sources/CriticalQueryActualLateNativeCriticalNominalSignedComplete.lean) | $\lfloor\sqrt{2n}+t n^{1/3}\rfloor_+$ for each fixed real $t$ |
| [Growing sample and predetermined masks](Sources/JSP960CriticalGrowingWindowEndpoints.lean) | All integer sizes through $\lfloor\sqrt{2n}+n^{1/3+1/10240}/8\rfloor$ |
| [Separation with a known host](Sources/JSP960SupercriticalQueryContrastEndpoints.lean) | Multiplier 3.7 and each fixed multiplier strictly above 4 |

These entries identify prior checks and exclude wider sample extensions. The separation test *given a host* concerns a different experiment from the unconditional full-graph comparison verified in the continuation.

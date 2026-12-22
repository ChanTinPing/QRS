# Graph-colouring proofs on Lean 4.37.1

Each run started with a fresh project build directory and the external
package objects for Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
The [verifier](../../verify.py) checked the Git blobs of all sources in
the import closure, compiled the modules and imported the endpoint in a
separate Lean process. Every theorem in that closure used at most
`propext`, `Classical.choice` and `Quot.sound`. The linked excerpts contain
the build identity, audit totals, endpoint types and axiom reports.

| Run | Committed sources | Built modules | Modules with theorems | Theorems | Endpoints | Files with warnings | Warnings |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Erdős–Rényi](er.txt) | `be6b6eb450110401ff15ed7ac93392443265ba41` | [911](../../er/IMPORT-OBJECTS.tsv) | 911 | 8,461 | 1 | [46](../../er/UPSTREAM-WARNING-OBJECTS.tsv) | 76 |
| [Regular](regular.txt) | `5dad794c4da95954a2ffc845e85748e90cd4a2d0` | [917](../../regular/IMPORT-OBJECTS.tsv) | 916 | 6,638 | 2 | [29](../../regular/UPSTREAM-WARNING-OBJECTS.tsv) | 35 |
| [Zigzag](zigzag.txt) | `5dad794c4da95954a2ffc845e85748e90cd4a2d0` | [734](../../zigzag/IMPORT-OBJECTS.tsv) | 733 | 7,258 | 3 | [5](../../zigzag/UPSTREAM-WARNING-OBJECTS.tsv) | 5 |

The audit counts a module when it encounters a theorem declared there.
The build includes modules with no theorem declarations as well.
Only the exact blobs in the linked warning lists emitted warnings.
Every other module was compiled with warnings treated as errors.
The runs share sources. Adding their counts would count shared files and
theorems more than once.

## Reproduce from the repository root

Prepare the pinned packages with `lake exe cache get`. In a checkout of a
revision above, run the matching command. The same commands also check
later revisions while the source lists and source blobs remain unchanged.

```sh
python3 -B lean/lean-4.34.1/proofs/verify.py er --rev HEAD --packages .lake/packages -j 1
python3 -B lean/lean-4.34.1/proofs/verify.py regular --rev HEAD --packages .lake/packages -j 1
python3 -B lean/lean-4.34.1/proofs/verify.py zigzag --rev HEAD --packages .lake/packages -j 1
```

The standalone ER source list selects the [shared copy](../../../Response/SATGraph/Sew.lean)
of `Response.SATGraph.Sew`. The root Lake build selects the
[3-SAT copy](../../sat3/Response/SATGraph/Sew.lean), which omits an unused
`[Fintype A]` argument to `same_inventory`. The other 910 modules match.
Keep the builds separate. These standalone runs check compilation and
axioms. The [root comparison records](../../../../../docs/palomar/ACCEPTANCE.md)
report the separate checks against the Palomar statements.

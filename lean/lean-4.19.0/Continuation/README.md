# Whole-graph coefficient replay

**Historical verification with Lean 4.19.0 on Windows.** All 7,485 [project modules](MODULES.tsv) passed strict compilation. The [endpoint audit](checks/windows-complete/endpoints.txt) checked the three theorems and two identifications below. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. A separate [kernel replay](checks/windows-complete/kernel.txt) rechecked the safe declarations across 7,487 modules, including both identifications. See the [receipts and reproduction guide](checks/README.md).

The root [ActualThinPathAxiomAudit](Sources/ActualThinPathAxiomAudit.lean) imports the accepted-trace comparison and terminal handoff. The three verified declarations in [TrueFourCycleNativeTerminalEndpoints](Sources/TrueFourCycleNativeTerminalEndpoints.lean) are in the namespace `JSP960.TrueFourCycle`.

| Name | Statement |
| --- | --- |
| `uniformDeletion_C4_coefficient_eight_thirds` | Convergence in probability to $8/3$ under uniform live-triangle deletion, with realized density in the normalized score |
| `uniformDeletion_matched_edge_count_tv_one` | Separation in total variation from the static comparator using the actual edge-count distribution |
| `uniformDeletion_same_edge_count_mixture_tv_one` | Separation from arbitrary mixtures over feasible edge counts |

The [current comparison](../../../Palomar/TriangleWhole/README.md) uses the
Lean 4.37.1 root project. The closure manifest below pins this module
edition. The Windows reports above apply to the earlier source snapshot.
See [current checks by configuration](../../../docs/palomar/ACCEPTANCE.md).

## Source selection

The import closure contains 7,485 modules. Run `python replay.py --plan-only` to check their source digests, traverse the imports and count distinct public dependencies. The closure uses 5,003 files in `../Sources` and 2,482 files in `Sources`. Each row specifies the module, provider, exact SHA-256, Git blob identifier and source-selection stage. Eight module names occur in both trees. The continuation copy is selected for all eight. The driver selects the specified file for each name, compiles it with its own source root and exposes only validated objects to the next compiler process.

The input stages include the frozen source revision with the single r60 correction, two-sided restoration and adjacent repairs, the coefficient overlay, the independent comparison and the joint thin path. The archive providers were expanded into plain Lean sources. No recovery archive or historical project repository is needed for replay. The terms `cold` and `repair` in the manifest describe the origins of source selections only.

## From Lean definitions to the graph statistic

[JSP960EndpointNormalization.lean](JSP960EndpointNormalization.lean) proves `physicalCenteredC4Ratio_eq_manuscript` for a static graph on $n$ vertices. Write $q=|E|/\binom n2$ for its observed density and $A_{uv}=\mathbf 1_{\{uv\in E\}}-q$ for distinct vertices. The normalized statistic is

$$
\frac{\frac18\sum_{a,b,c,d\ \mathrm{distinct}} A_{ab}A_{bc}A_{cd}A_{da}}
{3\binom n4 q^5}.
$$

The sum counts each unoriented four-cycle eight times, once for each starting vertex and direction. The denominator uses the same observed density as the four centered factors. The normalization identity and the finite law identity below are separate from the 7,485 project modules. Both are included in the endpoint and kernel checks.

## Identifying the law in the TV statements

The [finite law identity](UniformDeletionLaw.lean) compares **every** Boolean event on the complete adjacency matrix. It equates the pushforward law used by the TV declarations to the recursion that averages uniformly over the currently live triangles, starting from the complete graph. The bijection sends all labels of `V ⊕ Bool` to `Fin (Fintype.card V + 2)`. Both extra labels are ordinary vertices. Thus the comparison includes every size $n\ge 2$ by taking $V=\mathrm{Fin}(n-2)$, with degree parity $(|V|+1)\bmod 2=(n-1)\bmod 2$.

This additional check imports two modules in the manifest and sits outside the 7,485-module closure. [Recorded axiom output](checks/UniformDeletionLaw.txt) covers the finite law identity alone. To check it after the replay, prepend the replay object directory to the same public dependency search path as the driver and run the following in this directory.

```sh
"$LEAN" --threads=1 -DwarningAsError=true --root=. UniformDeletionLaw.lean
```

## Strict source repairs

The [repair log](REPAIRS.tsv) records SHA-256 digests and reasons for the original Lean 4.19.0 repairs. The `strict-repair` stage identifies those source selections. The [current manifest](MODULES.tsv) pins each file after the 4.37.1 migration. A changed module and its dependants require fresh verification. Reuse elsewhere requires the same source digest and ordered dependency fingerprints.

The following changes affect how formulas are read or which bounds are available to the proof.

- [DirectLiteralScore](Sources/TrueFourCycleDirectLiteralScore.lean) groups the subtraction inside each of four factors in both signed products. This agrees with the centered statistic above.
- [TwoLegPrice](Sources/TrueFourCycleActualIndependentTwoLegPrice.lean) and [TwoLegAtRank](Sources/TrueFourCycleActualIndependentTwoLegAtRank.lean) bind the centered array as a matrix before squaring. The resulting entry sums over the intermediate vertex in the two-step walk.
- [RestorePrivateSlots](Sources/TrueFourCycleRestorePrivateSlots.lean) places the untouched-slot equivalence under the focus-cover hypothesis. [GivenChainCompatibility](Sources/TrueFourCycleIndependentOffShortActualGivenChainCompatibility.lean) likewise puts its equivalence under the admission hypotheses.
- [BoundaryNativeEndpoint](Sources/TrueFourCycleEffectiveSignedResourceProxyPathBoundaryNativeEndpoint.lean) proves the right-empty endpoint formula using the fixed-endpoint word equivalence, phase integral and Dyson expansion.
- [LinkPin](Sources/TrueFourCycleLongInjectiveLinkPin.lean), [EndpointCleanLower](Sources/TrueFourCycleLongInjectiveEndpointCleanLower.lean) and [PhysicalFrameSandwich](Sources/TrueFourCycleLongInjectivePhysicalFrameSandwich.lean) bound the lengths of both pieces of a charged walk by $m+1$. The finite-horizon lemmas use estimates through this length. The original all-length versions follow as corollaries.
- [ActualThickDebit](Sources/TrueFourCycleSameMOrdinaryActualThickDebit.lean), [ThickAbsoluteCompensator](Sources/TrueFourCycleSameMOrdinaryThickAbsoluteCompensator.lean) and [FromJointThin](Sources/TrueFourCycleSameMOrdinaryFromJointThin.lean) put the pointwise error inside the sum over time. Each band contains at most $n^2$ steps. The resulting error bounds are $7296n^{-6}$ for the thick band and $36480n^{-6}$ for the thin band, from per-step allowances of $7296n^{-8}$ and $36480n^{-8}$ respectively.
- [DisjointOwnerCoverage](Sources/TrueFourCycleThinDisjointOwnerCoverage.lean) uses a loss of at least one for a disjoint pair and at least two when the foci agree. The private classification would fail for equal foci and loss one. [DisjointReadout](Sources/TrueFourCycleThinDisjointReadout.lean) proves these bounds for the actual lifts, so the public theorem needs no extra hypothesis.

The [fresh long-sector proof](Sources/TrueFourCycleThinFreshLongSectorPath.lean) imports the [positive fresh estimate](Sources/TrueFourCycleThinPositiveFreshAnnealed.lean) directly. Both modules were already part of the audit closure.

## Running the checks

Use Python 3.11 or newer and an LF checkout. Run the following in this directory. Planning reads the exact project bytes and follows the import headers without starting Lean.

```sh
python replay.py --plan-only
```

For the current tools use the official Lean 4.37.1 toolchain at commit `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Prepare its dependencies at their manifest revisions and obtain their object cache with `lake exe cache get` in the Mathlib checkout. Set `LEAN` to the absolute path of the toolchain's actual Lean executable, `MATHLIB` to that checkout, and `OBJECTS` to a dedicated directory outside the source tree. [Current replay tools and microchecks](TOOLCHAIN-4.37.1.md)

```sh
python replay.py --lean "$LEAN" --mathlib "$MATHLIB" --objects "$OBJECTS" --keep-going
```

For source trees unpacked from GitHub archives, also pass `--archives DIR`. The directory should contain `mathlib.tar.gz` and a `.tar.gz` named after each package in the pinned Mathlib manifest. The driver checks archive commit identifiers and compares the unpacked Lean source bytes against archive members.

One coordinator schedules dependency-ready modules, prioritizing the longest remaining chain in the import graph. The default is one compiler at a time. To permit up to four independent modules, append `--jobs 4`. Additional workers start only if available memory can be measured and exceeds the reserve (6,144 MiB by default) by at least 3,072 MiB. This check is a launch heuristic. Each worker runs a separate compiler with `--threads=1 -DwarningAsError=true`. A failed module blocks its dependants. With `--keep-going`, independent branches can still run. A module receipt binds its source digest, the compiler and public object fingerprint, its ordered import fingerprints and its output digest. The driver checks those values before reuse. It writes `environment.json`, `replay.log`, module receipts under `.stamps`, and, only after a successful closure, `axioms.txt`. Each of the three targets must pass a fresh declaration check and depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

### Frontend worker compatibility mode

The historical `--warm` flag now selects a compatibility worker, with
one request per Lean process on 4.37.1. The worker reads the source header,
checks its imports against the plan and invokes the public Lean frontend
at trust level zero with warnings as errors. The coordinator retries
transport failures using the command-line compiler. With
`--review-repairs`, a confirmed source diagnostic can go directly to the
repair queue. A failed job cannot publish a receipt or release a dependency.
[Frontend worker](ReplayWorker.lean) · [Compatibility details](TOOLCHAIN-4.37.1.md)

Each worker receipt includes the SHA-256 of the Lean worker source. Both
receipt readers check it before reusing an already verified object. Omit
`--warm` to use the command-line compiler directly.

### Checking proof terms and the manuscript statements

The [normalization theorem](JSP960EndpointNormalization.lean) rewrites the physical statistic on the labelled carrier using the realized edge count divided by $\binom n2$. It counts each undirected simple four-cycle eight times in the ordered sum and uses $3\binom n4 q^5$ for the denominator after dividing that sum by eight.

After all 7,485 modules pass, run both commands below. Use the same toolchain, dependencies and object directory throughout. Append `--archives "$ARCHIVES"` to each command when using archived public sources.

```sh
python audit_endpoints.py --lean "$LEAN" --mathlib "$MATHLIB" --objects "$OBJECTS"
python check_kernel.py --lean "$LEAN" --mathlib "$MATHLIB" --objects "$OBJECTS"
```

Both commands lock the object directory, check the complete receipt chain, rehash public objects and compile the two supplementary proofs in fresh processes. The [endpoint audit](audit_endpoints.py) checks that each of the three endpoints and two identifications is a theorem declared in its expected module and uses exactly `propext`, `Classical.choice` and `Quot.sound`.

The [kernel pass](check_kernel.py) imports the pinned public libraries as a baseline. [KernelReplay.lean](KernelReplay.lean) reads each project object in dependency order, checks its imports and submits the safe declarations to Lean's kernel again. When separate modules produce the same equation theorem, the checker compares the signatures and checks each additional proof separately. Lean's replay API skips unsafe and partial declarations. The report counts them separately.

## Checking a partial run

The following command verifies local source and object hashes and recomputes their ordered dependency fingerprints against the recorded public fingerprint. It does not start a compiler, rehash the public environment or replace the final declaration audit. The optional export path must be a new file. If a worker finishes a dependency and its first child during this check, repeat the check for a consistent snapshot.

```sh
python check_receipts.py "$OBJECTS" --export checked.tsv
```

To request a pause after the current workers finish, place an empty file named `.stop-after-module` in the object directory. Remove the marker to resume with the same command.

## Optional repair mode

For a development run, `--review-repairs` keeps independent workers running after a failure and waits for a correction even when only blocked modules remain. A replacement manifest may include a failed module and its still-blocked descendants. The descendants must keep their original import lists. Only the failed modules reenter the ready queue. The coordinator compiles each descendant when all its dependencies have passed. It is unnecessary for a fresh replay of the committed files. Use the pause marker above to stop a waiting run.

Only a module that has already failed in the current run can be retried in place. Update its source and manifest row, preserving its prior imports in order. Additional imports are permitted only for project modules already verified in the same run. Once the files are ready, write the lowercase SHA-256 of the new manifest to a temporary file and atomically rename it to `.retry-manifest` in the object directory. Use the current manifest hash if that marker already exists at startup. The coordinator checks the whole source closure, rejects any changes outside the failed set, and rehashes the entire transitive dependency chain for the requested modules before scheduling fresh compiler processes. Failed modules cannot release dependants. Any later compilation uses the new dependency fingerprints. At the end the coordinator rechecks all project receipts and the public object fingerprint before the declaration audit. For other changes to imports or changes to any successfully compiled file, stop and restart the driver with the new manifest.

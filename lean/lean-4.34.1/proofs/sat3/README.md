# Random 3-SAT: exact threshold and Lean replay

[Paper](../../../../papers/sat3/README.md) · [Main Lean endpoint](SATReverseThresholdActual.lean) · [Independent original-model statements](SATReleaseModelAudit.lean)

With independent uniformly sampled signed clauses on three distinct variables, let the number of clauses satisfy $m(n)/n\to a$. At each fixed density strictly below the exact threshold, satisfiability has probability tending to one; above it the probability tends to zero. The companion model excludes repeated unordered signed clauses. No assertion is made at equality. The threshold lies in `(4.2667842939638, 4.2667842940245)`.

The two independent proof inputs are the planted-to-ordinary-model transfer on one common finite sampler and the certified stationary score estimate. The final module uses both inputs for the exact threshold. The acceptance file checks the probability ratios for both proper models, eventual positivity of their denominators, the density enclosure and the axiom reports. The [paper’s arithmetic replay](../../../../papers/sat3/attachments/CHECKS.md) is a separate reproducibility check.

## Replay records

The [Lean 4.37.1 receipt](checks/lean-4.37.1/README.md) verifies the complete 2,770-module closure with exact objects, both endpoints in LeanChecker, and the three paper attachments.

The [Windows build record](checks/windows-2026-12-15/README.md) records the original Lean 4.34.1 clean replay of all 2,745 project modules and nine axiom checks. The instructions below use the new pinned toolchain; the historical receipt does not certify that replay.

## Replay this directory from the export

Use Linux, Python 3.10 or newer with NumPy, and the pinned Lean 4.37.1 and Mathlib checkout in [lakefile.toml](../../lakefile.toml). Prepare Mathlib and its dependency objects (for example, `lake update` and `lake exe cache get`). Run the commands from `lean/lean-4.34.1/` in the source export. Choose new output paths outside the project; allow several GiB for generated sources and at least 4 GiB free for fresh object files after preparation.

```sh
python3 -B proofs/sat3/prepare.py /absolute/output/GENERATED
python3 -B proofs/sat3/freeze_release.py . 9f728ea1cae9fdc2d1cafc219d8872957935ab35 /absolute/output/sat3.index.json --generated /absolute/output/GENERATED
python3 -B proofs/sat3/cold_replay.py . /absolute/output/sat3.index.json .lake/packages/mathlib /absolute/output/NEW_OBJECTS --generated /absolute/output/GENERATED --lean /absolute/pinned/bin/lean
```

1. The preparation step reads only the included inputs. It reconstructs the exact integer matrix payload before generating the numerical certificates. It checks the exact generated source hashes and writes 625 Lean proof inputs. The [4.37.1 port manifest](generated-port.tsv) pins the original bytes and exact count for each adapted identifier or proof line. The resulting file must also match the release source hash.
2. The freeze step checks the reachable module names, import order, and exact bytes against the pinned independent closure. To repeat just that check using a previously frozen index, run `python3 -B proofs/sat3/verify_export.py . --index /absolute/output/sat3.index.json --generated /absolute/output/GENERATED`.
3. Cold replay builds in `NEW_OBJECTS`, which must not exist yet. It defaults to one Lean process; add `--jobs N` to build independent modules concurrently if memory permits. Use a persistent terminal session and save the log. If interrupted, reuse the verified `GENERATED` directory and index, and restart with a fresh object directory.
4. Success prints `COLD LEAN PASS: 2770 fresh modules; 9 axiom probes`. The endpoint is re-imported and its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The frozen import closure has **2,770 modules**. `SOURCE-ROOTS.tsv` tells the verifier where to find each logical module: 652 in the shared project's `Response/` tree, 1,493 checked in here, and 625 generated. Some `Response/` files intentionally use the exact SAT-specific version included here. This keeps the other paper replays byte-for-byte unchanged. The topological order and byte hashes are in the ten `closure-*.tsv` files and are checked even on a plain source archive. The replay builds all project objects afresh.

The only large archive treated as an input is the split compressed integer matrix. Its concatenated SHA-256 is `a3d69e5f705df0567a74eef2c18def71fbbfeb8ff1ae3d605fafdfdbc19bcf42`; the independently compared raw matrix SHA-256 is `24840f18dc9e111caf162e90df5b17bcfd57dad9f2bbff28945d5df6e07a4bc9`. These checks identify the certificate input files. Lean checks the certificate statements independently. The 186 exact integer row checks for `SATDotNorthMinusMoments.lean` are split across 24 small Lean modules to bound compiler memory. To reproduce their data and source, run `python3 -B proofs/sat3/north_row_certificates.py --check`.

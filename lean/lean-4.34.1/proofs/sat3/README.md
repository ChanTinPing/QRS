# Random 3-SAT: exact threshold and Lean replay

[Paper](../../../../papers/sat3/README.md) · [Main Lean endpoint](SATReverseThresholdActual.lean) · [Independent original-model statements](SATReleaseModelAudit.lean)

With independent uniformly sampled signed clauses on three distinct variables, let the number of clauses satisfy $m(n)/n\to a$. At each fixed density strictly below the exact threshold, satisfiability has probability tending to one. Above it the probability tends to zero. The companion model excludes repeated unordered signed clauses. No assertion is made at equality. The threshold lies in `(4.2667842939638, 4.2667842940245)`.

The two independent proof inputs are the planted-to-ordinary-model transfer on one common finite sampler and the certified stationary score estimate. The final module uses both inputs for the exact threshold. The acceptance file checks the probability ratios for both proper models, eventual positivity of their denominators, the density enclosure and the axiom reports. The [paper’s arithmetic replay](../../../../papers/sat3/attachments/CHECKS.md) is a separate reproducibility check.

## Lean 4.37.1, module edition

The [threshold Challenge](../../../../Palomar/Sat3/Challenge.lean) and
[statement map](../../../../Palomar/Sat3/README.md) specify the two finite
sampling conventions and the limiting assertions. Use the
[repository Lake project](../../../../lakefile.toml) and its committed
manifest. From the **repository root** run

```sh
lake exe cache get
lake build +Palomar.Sat3.Challenge +Palomar.Sat3.Solution
lake env python3 -B lean/lean-4.34.1/proofs/sat3/test_certificates.py
```

The proof is self-contained. Its 625 generated Lean modules are ordinary
tracked sources in [certificates](certificates/). They need no preprocessing,
external archive, network download or Python process during elaboration.
[NorthBytes](NorthBytes.lean) decodes a URL-safe base-64 spelling of
unsigned words or their complements to the same natural number literals
as the original hexadecimal macros. The first word is the least significant.
The kernel still checks the arithmetic proofs. The codec introduces no
trusted numerical decision procedure.

### Checking one matrix row

The archived integer matrix and the compact certificate can be checked
independently. From the repository root, run

```sh
python3 -B lean/lean-4.34.1/proofs/sat3/inputs/packed/generate_row79.py --check
lake build +NorthSameRow
```

The [Python check](inputs/packed/generate_row79.py) uses NumPy and the 30
[original matrix pieces](inputs/matrix/matrix.npy.gz.parts/) to reproduce
[the 2,496 entries of row 79](inputs/packed/NorthRow79Fixture.lean) with
zero-based indexing. It checks the compressed and uncompressed hashes.
To write the fixture to a new file, replace `--check` with `--output PATH`.

The [Lean proof](inputs/packed/NorthSameRow.lean) shows that decoding every
coordinate of `NorthCert.Block2.z79` gives the corresponding integer in
that row. It checks signed bounds and packing with `decide +kernel`.
This cross-check is independent of the threshold proof. The other
`inputs/packed/` Lean files are historical generator templates.
The compact build uses the [current decoder](NorthBytes.lean).

### Independent reproduction and strict replay

Use Python 3.10 or newer with NumPy and a fresh scratch directory outside
the repository. Run these commands from the repository root on Linux.
The first two commands after the variable assignments are optional checks
of the provenance of the compact sources.

```sh
export PYTHONUTF8=1
src=lean/lean-4.34.1
sat="$src/proofs/sat3"
out="$(mktemp -d)"
python3 -B "$sat/prepare.py" "$out/original"
python3 -B "$sat/pack_certificates.py" "$out/original"
python3 -B "$sat/north_row_certificates.py" --check
python3 -B "$sat/freeze_release.py" "$src" 4f7379fd617961c0945337c7cda81437405fdae1 "$out/sat3.index.json"
python3 -B "$sat/verify_export.py" "$src" --index "$out/sat3.index.json"
python3 -B "$sat/cold_replay.py" "$src" "$out/sat3.index.json" .lake/packages/mathlib "$out/objects" --lean "$(lean --print-prefix)/bin/lean"
```

* The [port manifest](generated-port.tsv) and [uncompressed source pins](generated-sources.tsv)
  identify the original generator output. Packing round-trips 36,426,911
  words and compares the result byte for byte with the committed Lean
  files. Their combined size falls from 591,833,995 to 271,498,611 bytes.
  For a separate reproduction, add `--output "$out/compact"` to the pack
  command. The audit, freeze and cold replay scripts accept this **compact**
  directory via `--generated "$out/compact"`.
* [SOURCE-ROOTS.tsv](SOURCE-ROOTS.tsv) selects 652 shared modules, 1,493
  SAT-specific sources and 625 compact certificates. The SAT versions
  of some `Response` modules take precedence in this closure. The ten
  `closure-*.tsv` files pin the exact 2,770 modules, their Git blob IDs
  and import order. Freezing and checking the index are static tests.
* Cold replay builds fresh objects with warnings treated as errors.
  It defaults to one worker. Increase `--jobs` only when memory permits.
  Success requires all 2,770 modules and nine axiom probes. This is a
  separate test from building the Palomar entry point and comparing its
  named theorems.

The [module edition model audit](checks/module-4.37.1/README.md) records
nine threshold and sampling checks plus the independent matrix row.

The [earlier Lean 4.37.1 receipt](checks/lean-4.37.1/README.md) predates
the module headers and compact spelling. The [original Windows record](checks/windows-2026-12-15/README.md)
used Lean 4.34.1 and 2,745 project modules. Both describe earlier source
snapshots. See the [current configuration records](../../../../docs/palomar/ACCEPTANCE.md)
for the checks on this edition.

The only large archive treated as an input is the split compressed integer matrix. Its concatenated SHA-256 is `a3d69e5f705df0567a74eef2c18def71fbbfeb8ff1ae3d605fafdfdbc19bcf42`; the independently compared raw matrix SHA-256 is `24840f18dc9e111caf162e90df5b17bcfd57dad9f2bbff28945d5df6e07a4bc9`. These checks identify the certificate input files. Lean checks the certificate statements independently. The 186 exact integer row checks for `SATDotNorthMinusMoments.lean` are split across 24 small Lean modules to bound compiler memory. To reproduce their data and source, run `python3 -B lean/lean-4.34.1/proofs/sat3/north_row_certificates.py --check`.

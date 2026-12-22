# QRS statements for Palomar

[QRS](../../README.md) · [Verification records](ACCEPTANCE.md) · [Issue 34](https://github.com/ChanTinPing/sun-prize-research/issues/34) · [Palomar contributor guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

All entries use the **repository root** as their Lake project. The first
link in each row opens the paper-to-Lean statement map. Each JSON lists
the declarations to compare. The adjacent YAML records the mathematical
sources, authorship, assistance, review and statement alignment.

| Entry | Compared result | Theorems | Files |
| --- | --- | ---: | --- |
| [QRS](QRS-REPRESENTATION.md) | Finite table representation, realization, transport and calibration | 7 | [Challenge](../../Challenge.lean) · [Solution](../../Solution.lean) · [JSON](../../comparator.json) · [YAML](../../formalization.yaml) |
| [Moments](../../Palomar/Moments/README.md) | Exact finite posterior-moment retention and witnesses | 7 | [Challenge](../../Palomar/Moments/Challenge.lean) · [Solution](../../Palomar/Moments/Solution.lean) · [JSON](../../Palomar/Moments/comparator.json) · [YAML](../../Palomar/Moments/formalization.yaml) |
| [Gram](../../Palomar/Gram/README.md) | Anchored finite matrix tests, selected comparison and converses | 8 | [Challenge](../../Palomar/Gram/Challenge.lean) · [Solution](../../Palomar/Gram/Solution.lean) · [JSON](../../Palomar/Gram/comparator.json) · [YAML](../../Palomar/Gram/formalization.yaml) |
| [Compression](../../Palomar/Compression/README.md) | One finite binary compressor for all valid trees | 1 | [Challenge](../../Palomar/Compression/Challenge.lean) · [Solution](../../Palomar/Compression/Solution.lean) · [JSON](../../Palomar/Compression/comparator.json) · [YAML](../../Palomar/Compression/formalization.yaml) |
| [Sat3](../../Palomar/Sat3/README.md) | Stationary root and strict threshold in both proper-clause models | 2 | [Challenge](../../Palomar/Sat3/Challenge.lean) · [Solution](../../Palomar/Sat3/Solution.lean) · [JSON](../../Palomar/Sat3/comparator.json) · [YAML](../../Palomar/Sat3/formalization.yaml) |
| [ER](../../Palomar/ER/README.md) | Fixed-palette sparse Erdős–Rényi colourability | 3 | [Challenge](../../Palomar/ER/Challenge.lean) · [Solution](../../Palomar/ER/Solution.lean) · [JSON](../../Palomar/ER/comparator.json) · [YAML](../../Palomar/ER/formalization.yaml) |
| [Regular](../../Palomar/Regular/README.md) | Typical chromatic number of simple regular graphs | 3 | [Challenge](../../Palomar/Regular/Challenge.lean) · [Solution](../../Palomar/Regular/Solution.lean) · [JSON](../../Palomar/Regular/comparator.json) · [YAML](../../Palomar/Regular/formalization.yaml) |
| [Zigzag](../../Palomar/Zigzag/README.md) | Chromatic fluctuation window for the dense random graph | 1 | [Challenge](../../Palomar/Zigzag/Challenge.lean) · [Solution](../../Palomar/Zigzag/Solution.lean) · [JSON](../../Palomar/Zigzag/comparator.json) · [YAML](../../Palomar/Zigzag/formalization.yaml) |
| [TriangleWhole](../../Palomar/TriangleWhole/README.md) | Centred four-cycle coefficient and separation at fixed edge counts | 4 | [Challenge](../../Palomar/TriangleWhole/Challenge.lean) · [Solution](../../Palomar/TriangleWhole/Solution.lean) · [JSON](../../Palomar/TriangleWhole/comparator.json) · [YAML](../../Palomar/TriangleWhole/formalization.yaml) |
| [TriangleSampling](../../Palomar/TriangleSampling/README.md) | Critical samples, growing windows, masks and known-host separation | 9 | [Challenge](../../Palomar/TriangleSampling/Challenge.lean) · [Solution](../../Palomar/TriangleSampling/Solution.lean) · [JSON](../../Palomar/TriangleSampling/comparator.json) · [YAML](../../Palomar/TriangleSampling/formalization.yaml) |
| [Triangle](../../Palomar/Triangle/README.md) | Maximum codegree after uniform triangle deletion | 1 | [Challenge](../../Palomar/Triangle/Challenge.lean) · [Solution](../../Palomar/Triangle/Solution.lean) · [JSON](../../Palomar/Triangle/comparator.json) · [YAML](../../Palomar/Triangle/formalization.yaml) |
| [SumFree](../../Palomar/SumFree/README.md) | Greedy sum-free sets in even cyclic groups | 1 | [Challenge](../../Palomar/SumFree/Challenge.lean) · [Solution](../../Palomar/SumFree/Solution.lean) · [JSON](../../Palomar/SumFree/comparator.json) · [YAML](../../Palomar/SumFree/formalization.yaml) |
| [Cube](../../Palomar/Cube/README.md) | The square-free process on the hypercube | 1 | [Challenge](../../Palomar/Cube/Challenge.lean) · [Solution](../../Palomar/Cube/Solution.lean) · [JSON](../../Palomar/Cube/comparator.json) · [YAML](../../Palomar/Cube/formalization.yaml) |
| [SpinGlass](../../Palomar/SpinGlass/README.md) | Long-range order, Gibbs limits, both corollaries and appendices | 10 | [Challenge](../../Palomar/SpinGlass/Challenge.lean) · [Solution](../../Palomar/SpinGlass/Solution.lean) · [JSON](../../Palomar/SpinGlass/comparator.json) · [YAML](../../Palomar/SpinGlass/formalization.yaml) |

The proofs are developed in this repository. Each Challenge includes
the definitions needed to read the statement and one explicit proof
hole per named theorem. The Solution imports the proofs and may give
translations to the model seen by the reader. Comparator checks the two
modules in separate environments. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. There are no definition holes.

## Reproduce one entry

Start in a fresh checkout of the desired full commit. Use elan, Git and the
[committed manifest](../../lake-manifest.json). The toolchain is
`leanprover/lean4:v4.37.1` and Mathlib is
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The two historical source
directory names are retained to preserve links. All entry points below
build from [one Lakefile](../../lakefile.toml).

```sh
git rev-parse HEAD
lake exe cache get
lake build +Challenge +Solution
lake comparator --config comparator.json --json
```

For a family such as `Cube` use its two module names and JSON file.

```sh
lake build +Palomar.Cube.Challenge +Palomar.Cube.Solution
lake comparator --config Palomar/Cube/comparator.json --json
```

Plain `lake build` selects the root Solution. Large proofs can take many
hours. Reduce `LEAN_NUM_THREADS` if memory is limited. `lake exe cache get`
obtains third-party objects. A fresh clone has no project objects. Do not
copy earlier QRS build products into it.

## Audit and comparison commands

The [local checker](../../scripts/palomar.py) uses Python 3.11+ with PyYAML.
It reads both manifests, checks installed package revisions, validates the
entry files and scans recursive Challenge imports with Lean's header parser.
The permitted imports come from Lean, Mathlib and the dependencies locked
by that Mathlib revision. By default it checks all families. It prints
display warnings above 300 lines or 32 KiB and rejects Challenges over
1,000 lines or 100 KiB. It can also check all source headers in the checkout,
including unused files.

```sh
python3 -B scripts/check_lean_sources.py --list --ref HEAD
python3 -B scripts/lake_roots.py
lake env python3 -B scripts/palomar.py --snapshot --headers
lake env python3 -B scripts/palomar.py --snapshot --compare QRS Cube
```

`--build` compiles both modules and checks `#print axioms` for every target.
`--compare` includes that work and checks Comparator's verdict, exact target
list, statement and axiom comparison, exports and Lean kernel result. The
reports are local to `.lake/palomar/`. With `--snapshot --compare` the checker
also writes one Chinese issue-34 checklist per selected entry, for example
`.lake/palomar/Cube.md`. Each draft names the checked commit and the actual
axioms of each theorem. It leaves the public URL check, rights assessment
and platform decisions open.

For a clean rebuild, prepare the dependencies in a fresh checkout at the
intended SHA. Run this before any QRS target has been built.

```sh
lake exe cache get
lake env python3 -B scripts/palomar.py --snapshot --headers --cold --compare
```

`--cold` requires `--snapshot` and either `--build` or `--compare`. It checks
the standard project output directory before launching a single build
for all selected entries. An existing nonempty `.lake/build` stops the
run. The checker leaves every file in place. External dependency caches
are allowed. Shared QRS modules compile once per batch. The JSON and each
checklist record whether this initial check ran.

For the upstream metadata parser, check
out [PalomarSubmission at the pinned commit](https://github.com/PalomarRegistry/PalomarSubmission/tree/4c7792e7e9c6f18ecca39492492cdfa99bc32215)
separately and pass `--official /path/to/PalomarSubmission`. That option
runs the metadata parser and, with `--headers` or `--snapshot`, the upstream
source requirements check. The script reports local evidence only. Run
`python3 -B scripts/test_palomar.py` for the checker’s regression tests.

On Windows, ensure Git's `usr/bin` tools are available on `PATH`. Comparator's
Linux sandbox is unavailable there. For code you have reviewed and trust,
the following local-only command explicitly disables the sandbox.

```powershell
$env:PATH += ";C:\Program Files\Git\usr\bin"
$env:LEAN_NUM_THREADS = "2"
lake env python -X utf8 -B scripts/palomar.py --compare --no-sandbox QRS
```

### Source selection

[The root generator](../../scripts/lake_roots.py) maps the flat replay
modules to their source directories. Run it with `--write` after changing a
module inventory. The triangle continuation's [provider list](../../lean/lean-4.19.0/Continuation/MODULES.tsv)
selects the intended versions of eight overlapping modules. Its fork decoding
compatibility lemma is also needed by the sample proof. The SAT-specific
versions of shared names come last in the Lake configuration so that Lake
uses the versions in the [SAT inventory](../../lean/lean-4.34.1/proofs/sat3/SOURCE-ROOTS.tsv).

All 625 [compact 3-SAT certificates](../../lean/lean-4.34.1/proofs/sat3/certificates/)
are ordinary Lean files in the checkout. They occupy 271,498,611 bytes.
The [reproduction guide](../../lean/lean-4.34.1/proofs/sat3/README.md)
checks the original generated blobs and the exact integer payload before
comparing the compact files. No generator runs during the Lake build.

## Official checks and publication

Each configuration is a separate prospective entry. Use the full 40-character
SHA from a clean public checkout of `ChanTinPing/QRS` and leave `project_path`
empty. Use the repository-relative JSON and YAML links from the same row
above. For example, the two paths for Cube are `Palomar/Cube/comparator.json`
and `Palomar/Cube/formalization.yaml`.

GitHub requires the workflow file on the repository's default branch
before it will accept a [manual dispatch](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/manually-run-a-workflow).
On a review branch the file can be inspected and its input checks tested
locally. Pushing a branch alone does not start a run.

The [manual preflight workflow](../../.github/workflows/palomar-full-preflight.yml)
calls the pinned verifier with `mode=full` and `execution_profile=palomar-standard-v1`.
It uses a new 12-character lowercase alphanumeric request ID and requires an
accurate authorization relationship. It defaults to the YAML beside the
chosen JSON. Confirm the verifier revision on the intended run date. Record
the public SHA, run URL and mechanical report for each row independently.

The [Apache licence](../../LICENSE) has an explicit [scope](../../LICENSE-SCOPE.md).
The project must confirm the right to archive and redistribute the entire
snapshot, including papers and third-party material, before proceeding.
Local checks cannot establish those rights. Official preflight, submission
to the platform, editorial review and permanent public registration are
separate steps. This branch grants no authority to submit or register.

# QRS statements for Palomar

[QRS](../../README.md) · [Licence and attribution](../../LICENSE-SCOPE.md) · [Palomar contributor guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

Each of the nine papers has **one Comparator configuration**. Together
they name 58 theorems. All entries use the repository root as their Lake
project. Each row links to a paper-to-Lean guide, the statements and
proofs, the Comparator input and the metadata for that paper.
Use the JSON and YAML paths relative to the repository root. Leave `project_path` empty.

| Paper | Compared results | Theorems | Files |
| --- | --- | ---: | --- |
| [QRS](QRS-REPRESENTATION.md) | Finite responses, record transport, moments, Gram comparisons and tree compression | 23 | [Challenge](../../Challenge.lean) · [Solution](../../Solution.lean) · [JSON](../../comparator.json) · [YAML](../../formalization.yaml) |
| [Sat3](../../Palomar/Sat3/README.md) | Stationary root and strict threshold in both proper-clause models | 2 | [Challenge](../../Palomar/Sat3/Challenge.lean) · [Solution](../../Palomar/Sat3/Solution.lean) · [JSON](../../Palomar/Sat3/comparator.json) · [YAML](../../Palomar/Sat3/formalization.yaml) |
| [ER](../../Palomar/ER/README.md) | Fixed-palette sparse Erdős–Rényi colourability | 3 | [Challenge](../../Palomar/ER/Challenge.lean) · [Solution](../../Palomar/ER/Solution.lean) · [JSON](../../Palomar/ER/comparator.json) · [YAML](../../Palomar/ER/formalization.yaml) |
| [Zigzag](../../Palomar/Zigzag/README.md) | Chromatic fluctuation window for the dense random graph | 1 | [Challenge](../../Palomar/Zigzag/Challenge.lean) · [Solution](../../Palomar/Zigzag/Solution.lean) · [JSON](../../Palomar/Zigzag/comparator.json) · [YAML](../../Palomar/Zigzag/formalization.yaml) |
| [Regular](../../Palomar/Regular/README.md) | Typical chromatic number of simple regular graphs | 3 | [Challenge](../../Palomar/Regular/Challenge.lean) · [Solution](../../Palomar/Regular/Solution.lean) · [JSON](../../Palomar/Regular/comparator.json) · [YAML](../../Palomar/Regular/formalization.yaml) |
| [Triangle](../../Palomar/Triangle/README.md) | Maximum codegree, sampled adjacency laws and whole-graph separation | 14 | [Challenge](../../Palomar/Triangle/Challenge.lean) · [Solution](../../Palomar/Triangle/Solution.lean) · [JSON](../../Palomar/Triangle/comparator.json) · [YAML](../../Palomar/Triangle/formalization.yaml) |
| [SumFree](../../Palomar/SumFree/README.md) | Greedy sum-free sets in even cyclic groups | 1 | [Challenge](../../Palomar/SumFree/Challenge.lean) · [Solution](../../Palomar/SumFree/Solution.lean) · [JSON](../../Palomar/SumFree/comparator.json) · [YAML](../../Palomar/SumFree/formalization.yaml) |
| [Cube](../../Palomar/Cube/README.md) | The square-free process on the hypercube | 1 | [Challenge](../../Palomar/Cube/Challenge.lean) · [Solution](../../Palomar/Cube/Solution.lean) · [JSON](../../Palomar/Cube/comparator.json) · [YAML](../../Palomar/Cube/formalization.yaml) |
| [SpinGlass](../../Palomar/SpinGlass/README.md) | Long-range order, Gibbs limits, both corollaries and appendices | 10 | [Challenge](../../Palomar/SpinGlass/Challenge.lean) · [Solution](../../Palomar/SpinGlass/Solution.lean) · [JSON](../../Palomar/SpinGlass/comparator.json) · [YAML](../../Palomar/SpinGlass/formalization.yaml) |

The QRS entry includes the finite compression result from its verification
supplement. The triangle-removal entry uses the same uniform deletion
law for three observation scales. The supporting directories
`Moments`, `Gram`, `Compression`, `TriangleSampling` and `TriangleWhole`
contain proofs and reading guides for these two papers.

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

For a paper such as `Cube` use its two module names and JSON file.

```sh
lake build +Palomar.Cube.Challenge +Palomar.Cube.Solution
lake comparator --config Palomar/Cube/comparator.json --json
```

Plain `lake build` selects the root Solution. Large proofs can take many
hours. Reduce `LEAN_NUM_THREADS` if memory is limited. `lake exe cache get`
obtains third-party objects. A fresh clone has no project objects. Do not
copy earlier QRS build products into it.

## Verification records

Read the exact revision from `git rev-parse HEAD`. A passing report covers
only its named commit and configuration. Historical logs in the linked
research collection apply to those earlier sources. Registration also
requires a separate review and publication decision.

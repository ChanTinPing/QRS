# Replaying the graph-colouring and spin-glass results

Run these commands from [the Lean 4.34.1 project](../lakefile.toml). Each row checks the sources for one paper. The three graph-colouring proofs share files and together use 2,474 distinct Lean source paths. The spin-glass proof adds 211 paths.

| Result | Source and import check | Sources | Exact warning exceptions |
|---|---|---:|---:|
| [Erdős–Rényi](er/PORTABLE-REPLAY.md) | `python3 proofs/verify.py er --plan-only` | 911 | 369 |
| [Regular](regular/REPLAY.md) | `python3 proofs/verify.py regular --plan-only` | 917 | 759 |
| [Zigzag](zigzag/REPLAY.md) | `python3 proofs/verify.py zigzag --plan-only` | 734 | 143 |
| [Long-range spin glasses](spin-glass/REPLAY.md) | `python3 proofs/verify.py spin-glass --plan-only` | 211 | 0 |

The default mode uses the project files in place, including in an unpacked source archive without Git. It reads source bytes without rewriting line endings. With `--rev HEAD`, the verifier instead reads the committed project at the current Git prefix. No earlier revision is required. Use Python 3.10 or newer.

Each paper has its own pinned manifest paths and hashes. An inherited file may emit warnings only in a proof that explicitly allows its exact blob. Missing files, changes to a list or a source, extra unreachable modules, unresolved local imports and duplicate module names fail the check. Paths in the manifests are relative to **this Lean project**, including `Response/` for shared modules and `proofs/<paper>/` for additional modules.

## Compile and check the theorem statements

Use the [pinned Lean toolchain](../lean-toolchain) and Mathlib revision in [lakefile.toml](../lakefile.toml). Prepare the external libraries, for example with `lake update` and `lake exe cache get`. Remove `--plan-only` from the chosen command and use `-j 1` for a single compiler job. To use a separate pinned package checkout, pass `--packages PATH` for the directory containing the Mathlib checkout and its dependencies.

The driver copies the checked project sources into a fresh build directory under `.lake/`, rebuilds the dependency graph and separately imports the endpoint. It prints the types and axioms of the named results and checks the project theorems for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. A source check alone never counts as this Lean replay.

## Spin-glass kernel replay

For [spin glasses](spin-glass/REPLAY.md) the verifier also checks every local declaration, verifies the selected results are local theorems, and compares the imported names and kinds with a [second pass through Lean's kernel](SpinGlassReplay.lean). The driver is pinned separately from the 211 mathematical modules. It uses the same Lean installation and trusts the external package objects.

To test that the checks detect changes to the inventory, a conflicting proof or an external module that imports a local one, run `python3 proofs/test_spin_glass_replay.py`. These [small examples](test_spin_glass_replay.py) need only Python and the Lean toolchain. Use the full command above for the paper.

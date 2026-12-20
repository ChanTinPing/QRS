# QRS theory on Lean 4.37.1

The 80-module import closure of `Response.QRS` (74 theory modules and six shared
dependencies) compiled from scratch on Lean 4.37.1 and pinned Mathlib. The
post-build audit checked all 1,019 theory theorem declarations and found only
`propext`, `Classical.choice`, and `Quot.sound` as axiom dependencies.
See the [cold replay receipt](QRS-COLD-REPLAY.md) for the exact source and compiler
pins and the build log.

From the enclosing Lean project (the directory containing `lakefile.toml`), use elan, Git, and Python 3.10 or later:

```sh
lake update
lake exe cache get
lake env python3 proofs/qrs-4.37.1/replay.py --project . -j 2
```

If the pinned Mathlib package and its cache are already prepared, only the last command is needed. The script checks the exact source lock and the Lean, Mathlib, and eight transitive dependency Git pins, builds the entire theory closure into an empty temporary object directory, and runs the theorem audit against those objects. It uses the prepared Mathlib object cache rather than rebuilding Mathlib. Pass `--check-environment` to check all pins without compiling, or `--plan-only` to check the source lock alone without Lean.

The other papers and Palomar submission format are outside this receipt.

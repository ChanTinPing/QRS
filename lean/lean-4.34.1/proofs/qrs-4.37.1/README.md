# QRS theory on Lean 4.37.1

The [module source lock](QRS-THEORY-SOURCES.tsv) covers 74 QRS modules and
six shared dependencies. It records a Git blob identifier and a SHA-256
digest for each Lean source. [The replay](replay.py) checks those bytes,
the [audit source](AuditTheory.lean), the compiler commit and the locked
revisions of Mathlib and its eight dependencies.

Run these commands in the [standalone project](../..) with elan, Git and
Python 3.10 or later.

```sh
python3 -B proofs/qrs-4.37.1/replay.py --project . --plan-only
lake exe cache get
lake env python3 -B proofs/qrs-4.37.1/replay.py --project . -j 2
```

A full run compiles all 80 modules in an empty temporary object directory.
The search path includes that directory and the external dependency
objects. The 74 QRS modules and the final audit treat warnings as errors.
Use `--check-environment` for a check of source and dependency pins
without compilation. With the dependencies already available in the
repository project, the same check or replay can run from the repository
root with `--project lean/lean-4.34.1 --packages .lake/packages`.

The audit uses `import all` for every QRS module to include private and
compiler-generated declarations. It checks the defining module of each
theorem, including names outside the `Response.QRS` namespace, and rejects
any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`.
See the [comparison index](../../../../docs/palomar/README.md) for the
separate paper-facing statements and their checks.

## Module replay on 22 December 2026

The [single-worker transcript](MODULE-REPLAY.txt) records a successful
empty-directory build on Windows. The audit found 1,121 theorems owned
by the 74 QRS modules. Of those, 775 had names under `Response.QRS`.
The only axioms found were the three listed above. The transcript includes
selected statements, axiom lists and all 80 build confirmations.

From the repository root the command was

```sh
python -X utf8 -B lean/lean-4.34.1/proofs/qrs-4.37.1/replay.py \
  --project lean/lean-4.34.1 --packages .lake/packages -j 1
```

| File | SHA-256 |
| --- | --- |
| Source lock | `a4bae2ab1f13084eb5b48117d7f70585778a956de62fd45d062635ad9d962148` |
| Audit | `a0c555da5397ad3d9372924036ffdb7150f05241d96d4f747a40957706612e98` |
| Transcript (UTF-8, LF) | `11e024919c3ad826f932a28d3c16c39f359668539e5c7947a7c4cf0f39d763e4` |

## Historical replay

The [earlier receipt](QRS-COLD-REPLAY.md) and its
[source and object hashes](QRS-THEORY-SOURCES-AND-OBJECTS.tsv) describe
commit `cd3e57777bf0b45abb9db80f2ce81a9bd44d2b19` before the module port.
Its [audit script](https://github.com/ChanTinPing/QRS/blob/cd3e57777bf0b45abb9db80f2ce81a9bd44d2b19/lean/lean-4.34.1/proofs/qrs-4.37.1/AuditTheory.lean)
selected 1,019 theorem declarations by namespace. The change to module
ownership changes which declarations are counted.

# QRS theory on Lean 4.37.1

The 80-module import closure of `Response.QRS` (74 theory modules and six shared dependencies) compiled on Lean 4.37.1 and the pinned Mathlib 4.37.1. All proof objects were produced on that toolchain during iterative migration. The final pass compiled 35 files and reused 45 current objects, including a source-identical object independently built in the ER lane. The migration log includes earlier failures and their successful retries.

A separate strict Lean process imported the theory and checked all 1,019 theorem declarations in `Response.QRS`. The only axiom dependencies were `propext`, `Classical.choice`, and `Quot.sound`. The TSV identifies the exact source bytes and audited object hashes.

From the enclosing Lean project, with elan and Git installed, reproduce just the theory:

```sh
lake exe cache get
lake build +Response.QRS
lake env lean -DwarningAsError=true proofs/qrs-4.37.1/AuditTheory.lean
```

The other papers and Palomar submission format are outside this receipt.

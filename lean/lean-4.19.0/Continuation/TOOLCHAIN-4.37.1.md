# Continuation verification tools on Lean 4.37.1

The current tools require the pinned Lean 4.37.1 compiler and Mathlib.
The published Lean 4.19.0 receipts remain evidence for the historical
snapshot. The microcheck described here exercises the current tools with
synthetic modules. [Historical replay](checks/README.md)

## Compilation and receipts

The coordinator compiles into a temporary directory before publishing
artifacts. A source using the Lean module system must produce all five
files. The receipt pins the public `.olean`, its `.olean.server` and
`.olean.private` parts, and the `.ir.sig` and `.ir` parts. A
non-module source produces one `.olean`. All parts are hashed before
publication, and the independent receipt reader checks all of them.
The new receipt schema is `jsp960-strict-replay-v3`. Start with a new
directory or allow the coordinator to rebuild older receipts.

The `--warm` compatibility worker handles one source per fresh Lean
process. Lean 4.37.1 keeps the module import state private, and the public
frontend does not reset process-global initializers between elaborations.
The worker uses the public frontend and verifies the source's module
name and imports before invoking it. Cross-request cache hits are zero.
The protocol requires both the matching reply and a successful process exit
before a staged object can be accepted. The standard command-line compiler
remains the default and handles worker transport failures.

## Independent kernel check

After validating the receipts, the checker loads the trusted public
baseline separately from the project objects. It parses the verified
source header and compares the object's ordered imports, including
visibility and meta flags. It reads the chained `.olean` parts in order,
holds the mapped regions and submits the private declaration table to
`Lean.Kernel.Environment.replay`. As in the historical tool, unsafe
and partial declarations are counted separately. Duplicate theorem
signatures must agree. Each additional proof is checked under a fresh
name in a throwaway kernel extension.

## Microcheck

Run the following command from the root checkout with the pinned toolchain installed.

```sh
python -B lean/lean-4.19.0/Continuation/test_replay_tools.py
```

The test needs no Mathlib checkout. It compiles a five-module fixture
through the command-line compiler and the isolated worker. It checks
receipt validation across all artifact parts, private kernel replay and
duplicate proofs. It also exercises rejection of an import plan mismatch,
a warning, changed or missing shards, a changed import visibility flag and
a type-invalid second theorem proof.

# Replaying the long-range spin-glass proofs

[Module edition cold replay and kernel receipt](checks/module-4.37.1/README.md) · [Pre-module replay](checks/lean-4.37.1/README.md)

[Paper](../../../../papers/spin-glass/README.md) · [Theorems](../../../../papers/spin-glass/attachments/VERIFICATION.md) · [Formula index](../../../../papers/spin-glass/attachments/FORMALIZATION.md) · [Lean import](SpinGlass.lean) · [Verification records](checks/windows-2026-12-17-full/README.md)

## Run the verifier

Work in [lean/lean-4.34.1](../../lakefile.toml), with Python 3.10 or later. The first command checks the pinned manifests, all 211 local proof sources, the import graph and the replay driver. It works in an unpacked export without Git, Lean or Mathlib. Preserve the source bytes, including line endings.

```sh
python3 proofs/verify.py spin-glass --plan-only
```

For the mathematical check, install Git and elan. Select the [project toolchain](../../lean-toolchain) by running the commands in the project directory. Prepare the dependencies once and run the full verifier.

```sh
lake update
lake exe cache get
python3 proofs/verify.py spin-glass -j 2
```

On Windows use `python` if that is the name of the Python executable. Choose `-j 1` to minimize concurrent compiler processes. The current verifier uses Lean 4.37.1 and checks the Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. See [Mathlib's dependency manifest](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json).

- **Use a prepared cache.** Skip the Lake commands and pass `--packages /path/to/.lake/packages` to the verifier. Point to the common directory containing `mathlib`, `Qq`, `batteries` and the other package checkouts. Retain Mathlib's Git metadata even when the paper itself is an export.
- **Choose the source.** The default `--rev EXPORT` uses the files next to the verifier. In a Git checkout, add `--rev HEAD` to read the committed proof sources, manifests and replay driver. The Python verifier itself runs from the current directory tree, so use a clean checkout of the revision you want to test.
- **Test the verifier.** The optional `python3 proofs/test_spin_glass_replay.py` runs two small passing examples, including private module declarations, and five intentional failures with Lean and Python alone.

## What a successful run checks

1. [verify.py](../verify.py) pins the [source manifest](IMPORT-OBJECTS.tsv), the empty [warning exception list](UPSTREAM-WARNING-OBJECTS.tsv) and the [replay driver](../SpinGlassReplay.lean). It resolves all imports from [SpinGlass](SpinGlass.lean), checks that the graph uses the entire manifest and compiles every local module in a new `.lake/proof-*` directory. All 211 modules compile with warnings treated as errors.
2. A fresh process compiles `AuditRelease.lean`, which imports the completed entry point. It checks the axiom dependencies of every local declaration, including definitions. It rejects local axioms, opaque declarations, unsafe or partial definitions, and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. For 186 named results it also checks local ownership and theorem status, then runs `#check` and `#print axioms`.
3. [SpinGlassReplay.lean](../SpinGlassReplay.lean) starts with the external dependencies alone. It reads the freshly compiled local objects as data and submits the declarations to Lean's kernel in dependency order. A repeated theorem name is allowed only for the identical statement and proof. The driver checks the replayed declarations and enumerates the names actually added by the kernel.
4. The Python verifier sorts the two inventories, checks uniqueness, and compares every name and declaration kind. It prints the totals and the SHA-256 digest of the sorted inventory. The historical Lean 4.34.1 Windows run ended with

```text
Matched 3685 imported declarations. SHA-256 f02bc8ece02d22a375b1a6081c0e8bfc576b64bc86dc7290752e0f57c509d608
```

The [module edition](checks/module-4.37.1/README.md) checked 3,710 declarations,
including 2,994 theorems. The earlier Lean 4.37.1 cold replay checked 3,708.
Each count and digest describes the inputs of that particular run.
[Historical Windows receipt](checks/windows-2026-12-17-full/README.md) · [Published Lean 4.37.1 receipt](checks/lean-4.37.1/README.md)

The build directory printed at startup contains `AuditRelease.lean`, `AuditNames.tsv`, `KernelNames.tsv`, `KernelReplay.log` and the freshly built objects. In both inventories, `T` marks a theorem and `C` marks another declaration. For the digest, sort the lines in Python's default string order, join with a single LF, include a final LF and encode as UTF-8.

## Trust and scope

Both passes use the selected Lean kernel. The source build checks each module with its own imports. The replay rechecks the combined local declaration set in one kernel environment. It trusts the installed toolchain and the prebuilt external package objects. The archived runs also checked all external Git revisions separately. Compiler extensions, the generated audit file and the replay program are outside the count of mathematical declarations.

The replay program adapts the [Lean checker](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/LeanChecker.lean) and carries its own [Apache 2.0 license](../SpinGlassReplay.LICENSE).

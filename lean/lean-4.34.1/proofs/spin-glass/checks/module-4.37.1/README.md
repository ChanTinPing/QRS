# Long-range spin glasses on Lean 4.37.1 with modules

The [checked revision](https://github.com/ChanTinPing/QRS/tree/be6b6eb450110401ff15ed7ac93392443265ba41/lean/lean-4.34.1)
is `be6b6eb450110401ff15ed7ac93392443265ba41`. The [transcript](cold-replay.txt)
includes every named statement, its axiom report and the kernel counts.
The local build path and trailing spaces have been removed.

The verifier rebuilt 211 modules in a fresh object directory. It treated
warnings as errors and used the pinned external Mathlib cache. The import
audit found 3,710 declarations, including 2,994 theorems. It checked the
ownership and theorem status of all 186 named endpoints. The only axioms
found were `propext`, `Classical.choice` and `Quot.sound`.

The [replay driver](../../../SpinGlassReplay.lean) started from the external
dependencies and read the compiled module data, including private shards.
It encountered 3,751 records, with 41 repeated proofs. After validating
the repetitions it produced exactly the same 3,710 names and declaration
kinds as the import audit. The SHA-256 digest of the sorted inventory is
`a8762c92fcef4a99675bd64dc8a485bc244a935485212f406186610b2602e4a7`.
Both checks use Lean's own kernel.

| Input | Git object |
| --- | --- |
| [Manifest of proof sources](../../IMPORT-OBJECTS.tsv) | `43ffa7c9187acd20b703e1ff7b76a08c1806bd81` |
| [Replay driver](../../../SpinGlassReplay.lean) | `008183a5a8dd3d2da042a927c12556642eed4845` |
| Lean 4.37.1 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Mathlib | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |

To reproduce from the repository root at the checked revision, prepare
the pinned dependencies and then run the verifier. The [replay guide](../../REPLAY.md)
describes the inventory format and the trusted inputs.

```sh
lake exe cache get
python3 -B lean/lean-4.34.1/proofs/verify.py spin-glass --rev HEAD --packages .lake/packages -j 1
```

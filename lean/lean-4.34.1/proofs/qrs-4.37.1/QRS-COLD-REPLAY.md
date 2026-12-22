# QRS theory: cold Lean 4.37.1 replay

The portable replay built **80/80 modules into an empty object directory**: 74 theory
modules and their six shared source dependencies. The strict post-build import
audit found **1,019 theorem declarations**, with only `Quot.sound`,
`Classical.choice`, and `propext` as axiom dependencies. No project object
from an earlier build was reused. The pinned external Mathlib object cache
was prepared in advance, and all eight transitive dependency Git revisions
were independently checked against the pinned Mathlib manifest.

- Lean: `4.37.1`, compiler commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
- Mathlib: `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
- All 80 source bytes match theory checkpoint
  `cd3e57777bf0b45abb9db80f2ce81a9bd44d2b19`.
- [Source lock](QRS-THEORY-SOURCES-AND-OBJECTS.tsv) SHA-256:
  `5ea180a170b835764783a8132168cc17663221bd35ca24e2ea9f56d1e65e3db2`.
- [Axiom audit source](https://github.com/ChanTinPing/QRS/blob/cd3e57777bf0b45abb9db80f2ce81a9bd44d2b19/lean/lean-4.34.1/proofs/qrs-4.37.1/AuditTheory.lean) SHA-256:
  `abcf4941d981117367d7c7ac385dc0e3db8cc3e8e75e10a24996c8e17f00ae41`.
- [Cold replay log](QRS-COLD-REPLAY.log) SHA-256:
  `4f47fb68dca39cb5e6aff80d7e3d755de691e1b9fedffe6992b58defb6edffda`.

See [replay instructions](README.md). This receipt covers the QRS theory
closure, not the complete repository or Palomar packaging.

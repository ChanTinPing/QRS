# Lean projects

[Paper index](../papers/README.md) · [Statement index](../docs/palomar/README.md) · [Verification records](../docs/palomar/ACCEPTANCE.md)

All entries use **Lean 4.37.1** and Mathlib at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Use the
[root Lakefile](../lakefile.toml) for the Palomar entries. The version
numbers below are historical directory names. The nested projects retain
the source layouts and separate replay commands used by the papers.

| Sources | Coverage | Reproduction |
| --- | --- | --- |
| [QRS theory](lean-4.34.1/Response/QRS.lean) | Representation, transport, moments, Gram comparisons and compression | [Root comparison and three theory families](../docs/palomar/README.md) |
| [3-SAT](lean-4.34.1/proofs/sat3/README.md) | Strict threshold in both proper-clause models | [Compact certificates and cold replay](lean-4.34.1/proofs/sat3/README.md#independent-reproduction-and-strict-replay) |
| [ER](lean-4.34.1/proofs/er/PORTABLE-REPLAY.md), [regular](lean-4.34.1/proofs/regular/REPLAY.md) and [Zigzag](lean-4.34.1/proofs/zigzag/REPLAY.md) | Sparse and dense random graph colouring | [Replay drivers](../VERIFICATION.md#graph-colouring-replays) |
| [Triangle removal](lean-4.19.0/README.md) | Whole graph, samples and maximum codegree | [Base](lean-4.19.0/README.md) and [continuation](lean-4.19.0/Continuation/README.md) |
| [Sum-free sets](lean-4.34.1/Response/SumFree.lean) and [hypercube](lean-4.34.1/Response/Cube/UniformStep.lean) | Terminal sizes of the two greedy processes | [SumFree](../Palomar/SumFree/README.md) and [Cube](../Palomar/Cube/README.md) |
| [Spin glasses](lean-4.34.1/proofs/spin-glass/SpinGlass.lean) | Five main results, a lemma, two corollaries and two appendices | [Statement map](../Palomar/SpinGlass/README.md) and [replay](lean-4.34.1/proofs/spin-glass/REPLAY.md) |

Earlier LeanChecker, kernel and axiom logs record their own source
revisions. For this edition, compare the named declarations with the
commands in the [root guide](../docs/palomar/README.md#reproduce-one-entry).

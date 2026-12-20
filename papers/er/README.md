# The exact Erdős–Rényi colourability threshold from a single fixed-point branch

**[Read the complete paper (53 pages)](erdos-renyi.pdf)** · [LaTeX source and build](standalone/README.md) · [Proof supplement only (45 pages)](proof-supplement.pdf)

For every sufficiently large fixed $k$, the variational upper bound of Ayre, Coja-Oghlan and Greenhill is attained. The score on one contracting branch determines the threshold. The lower bound compares two warning assignments conditional on their entire shared neighbourhood tree.

The [theorem on page 4](erdos-renyi.pdf#page=4) gives the strict sides and the chromatic-number consequences. [ER I, §4](erdos-renyi.pdf#page=13) explains how to compute the root. The result does not settle three colours or the probability at equality.

The first page credits ChatGPT and Codex for their contributions to the arguments, Lean formalization and writing. The formal statements and the printed proofs follow different routes.

- [Supporting notes](attachments/README.md)
- **Verification:** [Proof details](attachments/VERIFICATION.md) · [Lean endpoint](../../lean/lean-4.34.1/proofs/er/ERThreshold.lean) · [Replay instructions](../../lean/lean-4.34.1/proofs/er/PORTABLE-REPLAY.md) · [Verification status](../../VERIFICATION.md)

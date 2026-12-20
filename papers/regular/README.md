# The chromatic number of random regular graphs at every sufficiently large fixed degree

**[Read the complete paper (31 pages)](regular.pdf)** · [LaTeX source and build](standalone/README.md) · [Proof supplement only (23 pages)](proof-supplement.pdf)

For every sufficiently large fixed degree $d$, one computable integer gives the chromatic number of a uniform simple regular graph with high probability through all orders $n$ with $nd$ even. A scalar sign test settles the one degree that earlier bounds might leave undecided.

The [integer rule on page 4](regular.pdf#page=4) gives the answer. [Two examples on page 7](regular.pdf#page=7) illustrate the [exact arithmetic](attachments/regular_colour_rule.py). They do not establish a numerical cutoff for the theorem.

The first page credits ChatGPT and Codex for their contributions to the arguments, Lean formalization and writing. The formal statements and the printed proofs follow different routes.

- [Supporting notes](attachments/README.md)
- **Verification:** [Lean endpoint](../../lean/lean-4.34.1/proofs/regular/DotRegularActualFinal.lean) · [Replay instructions](../../lean/lean-4.34.1/proofs/regular/REPLAY.md) · [Verification details](attachments/VERIFICATION.md) · [Verification status](../../VERIFICATION.md)

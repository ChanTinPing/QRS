# Low-temperature order in one-dimensional spin glasses with power-law interactions

**[Read the paper (PDF)](spin-glass.pdf)** · [LaTeX source and build](standalone/README.md)

This is the 27-page manuscript submitted to Hexagon on 20 December 2026 (project revision v3). The first page credits ChatGPT and Codex for their contributions to the research, Lean formalization and writing.

- **Results** · [Theorems and their hypotheses](attachments/VERIFICATION.md) · [Equations (1)–(29) and both appendices](attachments/FORMALIZATION.md)
- **Lean proofs** · [Import all results](../../lean/lean-4.34.1/proofs/spin-glass/SpinGlass.lean) · [General finite variance and weak uniqueness](../../lean/lean-4.34.1/proofs/spin-glass/Disorder.lean) · [Subsequential Gibbs laws](../../lean/lean-4.34.1/proofs/spin-glass/GibbsLimits.lean) · [Conditional site means](../../lean/lean-4.34.1/proofs/spin-glass/MetastateSites.lean)
- **Verification** · [Replay instructions](../../lean/lean-4.34.1/proofs/spin-glass/REPLAY.md) · [Clean builds and kernel replay](../../lean/lean-4.34.1/proofs/spin-glass/checks/windows-2026-12-17-full/README.md) · [Collection overview](../../VERIFICATION.md#long-range-spin-glasses)

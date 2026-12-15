# Proof sources for the exact random 3-SAT threshold

Read the [manuscript](../README.md) in order. This is a lookup table for sources
once a dependency is needed. The legacy identifiers locate the versions
cited inside the notes; they are not steps in a discovery narrative or
new author attributions. The dependency order is that of the manuscript.

**Related work.** [Achlioptas and Vorobyev, The random $k$-SAT threshold](https://arxiv.org/abs/2612.21251), Theorem 1.1, gives the same threshold for $k=3$ and covers all fixed $k\ge3$. For a comparison of the lower bounds, see their Condition 8.5 and Lemma 13.1 alongside our equation (3) and stationarity argument. The [Lean verification record](../../../VERIFICATION.md#random-3-sat) covers both strict sides for the original 3-SAT model.

## 1. Selected zero and the upper bound

| Role | Source | Legacy reference, where applicable |
| --- | --- | --- |
| Prediction that the survey-propagation complexity zero gives the threshold | [Mertens, Mézard and Zecchina](https://arxiv.org/abs/cs/0309020), §7, Conjecture 1 | Prior prediction |
| Select the orbit from $\delta_{1/2}$, locate the zero and prove the upper direction | [Achlioptas–Vorobyev v2](https://arxiv.org/html/2611.40512v2#S2), Theorem 2, Corollary 5, Proposition 3 and Table 1 | Prior upper bound and bracket |
| Selected 72-moment box, inverse-moment bound, and positive full-revelation rows | [Orbit bounds](planting/TRANSVERSE.md) and [checker](planting/verify_transverse.py) | South XVI, especially §§3–4, including its (7) |
| Lean result on the selected zero and the strict upper direction for finite formula models | [Certified statements](../../../lean/lean-4.34.1/Response/SATModel/Certified.lean) | Formal check of this step, distinct from the prior citation and from the [combined end-to-end theorem](../../../VERIFICATION.md#random-3-sat) |

## 2. Near-solutions, unmarked entropy and actual satisfiability

| Dependency order | Source | Legacy reference |
| --- | --- | --- |
| Control the squared derivative; identify the warning prior from the unmarked tree | [Squared derivative](derivative/NULL-CERTIFICATE.md), [endogeny proof](planting/ENDOGENY.md) | Abstraction IV (old split series); South XXI §1 |
| Extend the marked local law to a near-solution | [Soft-cover/extension proof](estimates/SOFT-COVER.md) | North II |
| Bound entropy of the observed formula, not of auxiliary warnings | [Observed matching](planting/TYPED-PLANTING.md) | South XXIV |
| Recover the forward information and uniformly erase the extra reverse information | [Reverse-report estimate](planting/REVERSE-REPORT.md) | South XXV |
| Cancel shared labels, reduce to the calibrated-channel comparison and obtain (4) | [One-channel reduction](planting/ONE-CHANNEL.md), §§2–6 | South XXVI |
| Turn zero limiting energy at the boundary into satisfiability strictly below, followed by proper-clause thinning | [Panchenko, Proposition 5.1](https://arxiv.org/html/2611.35973#S5); [Lean dilution bridge](../../../lean/lean-4.34.1/Response/SATModel/Transfer.lean) | Prior result / independently formalized conditional bridge |

## 3. Continuous sign and finite certificates

| Component | Source | Legacy reference |
| --- | --- | --- |
| One- and two-insertion identities; common normalized score | [Centred expansion](model/LOG-PRICE.md), [arm representation](sign/ONE-SIDED.md), [common entropy identity](sign/CHANNEL-CORE.md), [reflection](sign/REFLECTION.md), [finite Poisson background](model/REFLECTED-BACKGROUND.md) | sign I and XV for (5); reflected argument for (6) |
| Null end | [Corrected radial bound](sign/NULL-RADIAL.md), [low-end certificate](sign/NULL-CERTIFICATE.md) | sign XI–XII, not the older split note used for the derivative |
| Intermediate boxes | [Arm surrogate](planting/NULL-SURROGATE.md), [middle boxes](planting/MIDDLE.md) | South XXVII–XXVIII |
| Full-end and low-price comparison | [Stieltjes kernel](estimates/STIELTJES.md), [full-end rows](estimates/FULL-ROWS.md), [negative square](estimates/MIXED-SQUARE.md), [moving shape](sign/MOVING-FRAME.md), [two-pole comparison](sign/TWO-POLE-BARRIER.md) | North III–V; sign XIII–XIV |
| Large-price moment caps and common tail bounds | [Moment caps](planting/KAPPA-CAPS.md), [tail cut](estimates/FINE-CUT.md) | South XXIX; North VII |
| Two treatments of the overlap, and high boxes | [Mixed-moment cuts](planting/MIXED-CAPS.md), [common-warning inequality](estimates/COMMON-WARNING.md), [high boxes](estimates/HIGH-POSTERIOR.md) | South XXX; North VI–VIII |
| Shorter sign reduction with explicit remaining formal obligations | [One box and three faces](planting/ONE-BOX-THREE-FACES.md), [direct relative comparison](planting/DISK.md), [conditional Lean reduction](../../../lean/lean-4.34.1/Response/SAT/Faces.lean) | Optional simplified route, not a verified end-to-end replacement |

Additional sign estimate: [Which spectral blocks can escape damping in a one-cut posterior?](sign/TWO-MELLIN.md).

## Supplementary proof routes

The [finite-clock transfer](model/FINITE-CLOCK.md) explains the two strict sides, separately from the identification of the zero. The [sign guide](sign/README.md) covers the certified arithmetic for posterior comparisons. These local checks are not an unconditional lower bound.

## Background

These earlier notes provide notation, related estimates and alternative routes. Earlier filenames given in parentheses are historical references outside the proof map. Their other results are outside the scope of the threshold claim.

- [planting/HARD-FORESTS.md](planting/HARD-FORESTS.md)
- [planting/HIERARCHICAL-MELLIN.md](planting/HIERARCHICAL-MELLIN.md)
- [sign/HARD-ESCAPE.md](sign/HARD-ESCAPE.md)
- [sign/SOFT-LOG.md](sign/SOFT-LOG.md)
- [sign/STATIONARY-GAP.md](sign/STATIONARY-GAP.md)
- [derivative/NULL-SPINE.md](derivative/NULL-SPINE.md)
- [derivative/POSITIVE-SPINE.md](derivative/POSITIVE-SPINE.md)
- [derivative/SOFT-NEAR-FULL.md](derivative/SOFT-NEAR-FULL.md)
- [derivative/WEAK-SPLIT.md](derivative/WEAK-SPLIT.md)

For commands, hashes and recorded output use [numerical checks](CHECKS.md). For the status of Lean proofs see [coverage](../../../VERIFICATION.md#random-3-sat).

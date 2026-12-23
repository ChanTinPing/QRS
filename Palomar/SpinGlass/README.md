# Order and Gibbs limits in long-range spin glasses

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator](comparator.json) · [Metadata](formalization.yaml)

In the long-range Ising chain, the coupling at distance $r$ has standard
deviation proportional to $r^{-\sigma}$ with $1/2<\sigma<1$. Each overlap
compares two conditionally independent Gibbs replicas using the same
internal disorder and prior. The infinite-volume statements fix a
deterministic exhaustion before drawing the couplings. [Hexagon 2612.04728v1](https://hexagonmath.org/abs/2612.04728v1)

| Paper conclusion | Lean declaration | Quantifiers and scope |
| --- | --- | --- |
| Theorem 1, Gaussian overlap | `GaussianOrder.theorem_one` | The two infima run over every positive length and every measurable independent prior law with nonnegative, nonzero weights almost surely. Each distance uses the same limiting value. With unit weights, the high-temperature bound is $2/L$ for inverse temperatures in a sufficiently small symmetric interval. |
| Theorem 2 and Gaussian case of Theorem 5 | `FVGibbs.gaussian` | On one deterministic nested exhaustion, the origin contrast has squared mean at least 2 at every step. Almost surely every site detects nonmerging through a one-site cylinder. Both reversed Gibbs states occur as plus-exterior subsequential limits and the one-site means oscillate simultaneously. |
| Lemma 1 and Theorem 3, linear tilt | `BorelTilt.signed_full`, `BorelTilt.positive_full` | A measurable map into the closed Euclidean unit ball almost surely presents any Borel prior. The independent replicas share a single standard Gaussian field. The annealed signed log moment is bounded by $12a^2/v$ for $v>0$, $a\ge0$, and the mean negative part is bounded by the piecewise $D(v)$ of equation (11). |
| Corollary 1, hierarchy | `HEA.limits`, `QuantitativeHEA.high_temperature` | All depths, including depth zero, have a common low-temperature limit for the summed binary loss and squared overlap. Fresh Gaussian coordinates are used at different levels even for the same pair. The high-temperature bound $2^{1-n}$ holds up to the stated explicit threshold. |
| Theorems 4 and 5, finite variance | `Disorder.finite_variance` | The joint $(\beta,L)\to(\infty,\infty)$ limit allows arbitrary relative rates. Atomless laws give uniformity over all positive lengths. On the chosen deterministic exhaustion the origin's contrast fails to tend to zero in probability and its squared mean is eventually at least 2. For almost every disorder an asymmetric subsequential Gibbs state exists. Symmetry gives a reversed subsequential limit and oscillation of the plus-exterior magnetization at all sites on one full-measure set. |
| Appendix A, fixed negative threshold | `PowerTilt.power_full` | For $v\ge1$ and $0<a\le1$, the annealed probability of overlap at most $-a$, including equality, is bounded by $20v^{-a^2/1920}$. |
| Corollary 2, site means in the conditional state law | `FVGibbs.Metastate.Sites.disintegration_statistics` | For every fixed joint weak limit on the chosen exhaustion there is a disintegration over the disorder. Any such probability kernel has the same deterministic conditional asymmetric mass $a\ge1/2$. Almost every conditional state satisfies the Gibbs equations and has nonzero mean at every site exactly when it is asymmetric. Symmetry gives mass $a/2$ to each sign at each site. |
| Appendix B, code priors at fixed temperature | `LegacyCode.appendix` | One choice of code per length $L\ge128$ supplies the plain $M$-word and symmetric $2M$-word support for $M=\lfloor \exp(L/100)\rfloor$. The statement includes separation in spin and path coordinates, energy variance bounds and linear lower bounds on expected maximum and thermal energy. For $\sigma>1/2$ and each sufficiently large fixed inverse temperature, the probability of absolute overlap below $1/2$ has a positive lower bound. |

The finite chain uses ordinary distance on the segment and shortest-arc
distance on the cycle. A bond occupies one ordered coordinate with
increasing endpoints. In infinite volume the plus and minus exteriors
share the same disorder, and spin reversal carries one finite-volume law
to the other. The Gaussian result gives a one-site cylinder discrepancy,
which implies the paper's failure of agreement on all bounded local
tests. The finite-variance Gibbs statement uses weak convergence of
probability measures on infinite configurations. It checks the finite-region
conditional probability identities against every integrable measurable
exterior observable, with local fields obtained by distance-ordered
truncations. [Original verification and statement links](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/spin-glass/attachments/VERIFICATION.md)

Corollary 2 starts from a fixed joint weak limit. The constant $a$ may
depend on that limit. It is independent of the choice of disintegration,
the site and almost every realization of the disorder. The ten statements
do not separately assert existence of a deterministic joint subsequence,
realization of every support point along a single trajectory or reversal
invariance of the entire conditional kernel discussed in §9.3.

Panchenko's positivity theorem uses mixed Gaussian powers and random
coefficients. General remarks (i) asks whether a single linear term
suffices. Theorem 3 supplies that term at deterministic strength, with
a quantitative negative-overlap bound on the ball. The log-moment
estimate uses an exchange of replica partners and a Gaussian shift.
The chain applies the resulting positivity estimate across subintervals,
and the finite-variance argument adds a bounded-displacement,
variance-restoring comparison on crossing bonds. [Panchenko, pp. 2–3](https://arxiv.org/pdf/0708.2453#page=3) · [Hexagon proof](https://hexagonmath.org/pdf/2612.04728v1)

Kotliar, Anderson and Stein predicted a finite-temperature transition in
the long-range model. Fröhlich and Zegarlinski studied its high-temperature
phase. Okuyama and Ohzeki study a related transition with a ferromagnetic
bias along the Nishimori line. The compared low-temperature result is an
overlap limit for centred couplings. The high-temperature result uses unit
weights and an explicit finite-size bound. [Kotliar–Anderson–Stein](https://doi.org/10.1103/PhysRevB.27.602) · [Fröhlich–Zegarlinski](https://doi.org/10.1007/BF01209020) · [Okuyama–Ohzeki](https://arxiv.org/abs/2604.07130v2)

Gandolfi, Newman and Stein give the weak-uniqueness framework. Read's
positive-temperature Gibbs-state analysis in Appendix A.4 of his
metastate paper uses suitable cofinal cutoffs. Here the bound controls
the maximum over all larger radii while the finite-volume subsequence
is realized on the same disorder. The scope is the one-dimensional
power-law model, with statements about existence and symmetry of
subsequential states. [Gandolfi–Newman–Stein](https://doi.org/10.1007/BF02099766) · [Read](https://arxiv.org/abs/2108.11849v3)

The repository calls the manuscript its internal revision v3, which
appears publicly as Hexagon version v1. The Hexagon record cites the
earlier QRS Lean verification and says ChatGPT and Codex developed the
arguments and proofs, formalized them, performed checks and wrote the
paper in response to Chan Tin Ping's research prompt. It claims no
human checking of the derivations. Historical builds and axiom checks
cover the original Lean 4.34.1 proof. The comparison files require their
own verification on the release snapshot. The code uses Apache-2.0 and
the Hexagon manuscript is CC BY 4.0. [Hexagon provenance](https://hexagonmath.org/abs/2612.04728v1) · [Historical replay](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/lean/lean-4.34.1/proofs/spin-glass/checks/windows-2026-12-17-full/README.md) · [Code licence](../../LICENSE-SCOPE.md)

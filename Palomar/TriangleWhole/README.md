# Whole-graph separation after random triangle removal

[Triangle-removal paper](../Triangle/README.md) · [Shared Challenge](../Triangle/Challenge.lean) · [Proofs for this part](Solution.lean) · [Comparator](../Triangle/comparator.json) · [Metadata](../Triangle/formalization.yaml)

Begin with the labelled complete graph on $N$ vertices. Repeatedly
choose a current triangle uniformly and delete its three edges. Let
$P_N$ be the terminal graph law, $M$ the realized number of edges and
$q=M/\binom N2$. This part concerns the **entire labelled terminal
graph**. The comparison law first draws an edge count, then draws a
uniform triangle-free graph with that count and all degrees congruent
to $N-1$ modulo two. [Hexagon v1, Theorem 1](https://hexagonmath.org/pdf/2612.05250v1#page=1)

| Compared declaration in `Palomar.TriangleWhole` | Mathematical result |
| --- | --- |
| `centered_four_cycle_limit` | For every $\varepsilon>0$, the probability that $\big|T_q/(3\binom N4 q^5)-8/3\big|\ge\varepsilon$ tends to zero. The same observed $q$ centers all factors and appears in the denominator. |
| `matched_edge_count_tv_one` | The total variation distance to the mixture using the actual law of $M$ tends to one. |
| `arbitrary_mixture_tv_one` | The same limit holds for every sequence of nonnegative weights summing to one on the nonempty static fibers. |
| `conditional_tv_one` | For $M$ drawn under $P_N$, the total variation between $P_N(\cdot\mid M)$ and the uniform law on that fiber tends to one in probability. |

Here $T_q$ sums the product of four centered adjacency indicators over
unoriented simple four-cycles in the complete graph. The formal sum
enumerates four distinct labels in order and divides by eight for the
four choices of starting vertex and the two directions. The normalized
value is zero if its denominator vanishes. This is the statistic in
Theorem 4. [Hexagon v1, Theorem 4](https://hexagonmath.org/pdf/2612.05250v1#page=3)

The vertex type is written `V ⊕ Bool`, with $N=|V|+2$. Both Boolean
labels are ordinary vertices throughout the process. Taking
`V = Fin (N - 2)` covers every $N\ge2$. The Challenge computes the
probability of an individual graph by applying the decreasing-fuel
uniform-deletion recursion to the indicator of its full adjacency
matrix. Each legal move removes three distinct edges, so $\binom N2$
units of fuel suffice. The static comparison includes every nonempty
parity-constrained fiber regardless of its edge-count residue modulo
three. The paper's mixtures are included by assigning zero weight
outside $M\equiv\binom N2\pmod 3$. The matched mixture automatically
assigns zero mass to those sizes because each deletion removes three
edges. [Original finite law identification](../../lean/lean-4.19.0/Continuation/UniformDeletionLaw.lean)

The shared diagonal in a possible pair of deletions contributes to
the centered four-cycle limit. The matched-fiber separation uses a
color-switching estimate on the common mass of the two laws and a
degree-energy estimate under the terminal law. Together they eliminate
the common mass. This argument gives no concentration theorem for the
four-cycle statistic under every static fiber. Arbitrary weights are
covered by reweighting the common mass. The conditional statement is a
direct consequence of the matched mixture result in Theorem 1. Matched
total variation is the average within-fiber distance under
the actual edge-count law. The probability that this conditional
distance is at most $1-\varepsilon$ is bounded by the expected deficit
divided by $\varepsilon$. Zero-probability fibers make no contribution.
[Hexagon v1, color switching](https://hexagonmath.org/pdf/2612.05250v1#page=5) · [Original arbitrary-weight proof](../../lean/lean-4.19.0/Continuation/Sources/SameMFiberNativeSpecialization.lean)

The conditional comparison here gives the observer the **edge count** of
the full graph. The critical sampling part gives the observer the
**host** and tests a much smaller induced adjacency against a
triangle-conditioned independent-edge model. Maximum codegree is a
third result about the largest common-neighborhood count.
[Critical sampling](../TriangleSampling/README.md) · [Maximum codegree](../Triangle/README.md)

## Prior work and provenance

Bollobás and Erdős asked about the typical structure of the terminal
graph. Bohman, Frieze and Lubetzky obtained the terminal edge-count
exponent. The OpenAI preprint and Keevash obtained the sharp edge count.
An's fixed-pattern theorem gives leading survival probabilities and
leading counts, including the uncentered four-cycle count. Centering at
the observed density cancels leading terms, and the result here
determines the lower-order signed statistic at scale $3\binom N4 q^5$.
The same-edge-count comparison tests structure within the fibers.
[Bollobás–Erdős, Problem 3.61](https://web.math.pmf.unizg.hr/~vjekovac/EP/Some_of_Pauls_favorite_problems.pdf#page=6) · [Bohman–Frieze–Lubetzky](https://arxiv.org/abs/1203.4223v3) · [OpenAI preprint](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Sharp-Terminal-Leave-in-Random-Triangle-Removal-September-25-2026) · [Keevash](https://arxiv.org/abs/2610.20414v1) · [An](https://github.com/dawncx0825/JSP000960-triangle-removal/blob/d2ec5e3174cdbe4335d0c22c27fd75aff7af312b/paper/terminal-structure-revised.tex)

The December 15, 2026 continuation receipts record a strict Lean 4.19.0
replay of 7,485 modules, three asymptotic endpoints, two finite
identifications and a separate kernel replay. The Solution uses the
terminal endpoint module and both identifications to transport the
conclusions to the Challenge's probability tables and formula.
These historical records refer to the continuation's pinned manifest.
Fresh Solution and Comparator verification in the Palomar root project
is recorded separately. [Continuation replay](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/lean/lean-4.19.0/Continuation/checks/README.md) · [Audited types and axioms](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/lean/lean-4.19.0/Continuation/checks/windows-complete/endpoints.txt) · [Verification records](../../docs/palomar/README.md#verification-records)

Chan Tin Ping initiated the research and proposed comparing observations
at different scales. ChatGPT and Codex contributed mathematical arguments,
Lean formalization and writing. The Lean sources are Apache-2.0 under the
repository licence notice. [Hexagon provenance](https://hexagonmath.org/2612.05250v1) · [Lean licence](../../LICENSE-SCOPE.md)

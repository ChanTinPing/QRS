# The final size of the square-free process on the hypercube

The vertices of $Q_d$ are binary strings of length $d$. Two strings are
joined when they differ in exactly one coordinate. Begin with all the
vertices and no edges. Repeatedly add a uniformly chosen missing edge whose
insertion creates no four-cycle. At the first state without a legal edge,
let $M_d$ be the number of inserted edges. There are constants $0<c<C$ such
that

$$
\lim_{d\to\infty}
\Pr\!\left(c\,2^d d^{2/3}(\log d)^{1/3}
\le M_d\le C\,2^d d^{2/3}(\log d)^{1/3}\right)=1.
$$

All logarithms are natural. The logarithmic factor strengthens the known
lower bound for this same process. For researchers studying random greedy
graph and hypergraph processes, the square hypergraph is a useful test
case because it is linear yet has logarithmic degree and many short cycles.

## Paper and Lean

| Paper statement | Lean declaration | Correspondence |
| --- | --- | --- |
| [Hexagon v1, Theorem 1](https://hexagonmath.org/pdf/2612.05240v1#page=1) and [Appendix B](https://hexagonmath.org/pdf/2612.05240v1#page=16) | `Response.Cube.Sequential.johnson_pinto_steps : Response.Cube.Sequential.JohnsonPintoSteps` | The process starts at the empty edge set and makes successive uniform legal choices. Positive constants are selected independently of dimension. The joint event with both inequalities inclusive has probability tending to one through all natural dimensions. |

The [Challenge](Challenge.lean) represents each unoriented edge by its
coordinate direction and its endpoint with bit zero in that direction.
Every simple four-cycle alternates between two different directions.
Consequently forbidding all four sides of every coordinate square forbids
every four-cycle. The existing Lean
[`free_iff_no_cycle` and `legal_iff_no_cycle`](../../lean/lean-4.34.1/Response/Cube/Cycles.lean)
verify these interpretations. An event probability is the expectation
of its indicator under the stepwise uniform law. The available move set is
computed from the current edges, and the total number of edges is a
sufficient step budget since every move adds one unused edge.

Lean's scale uses $2^d\exp((2\log d+\log\log d)/3)$, which equals the
displayed scale for $d>1$ by the laws of exponentials and real powers.
The finitely many smaller dimensions are irrelevant to this limit.
The compared declaration gives order bounds with existential constants.
The sharper independent-tree equivalent and the precise early-count
equivalent in Proposition 1 are outside the entry. The upper bound concerns
the total edge count, allowing a small fraction of vertices to have
larger late degree.

The [Solution](Solution.lean) re-exports the existing
[stepwise endpoint](../../lean/lean-4.34.1/Response/Cube/UniformStep.lean).
The proof obtains the early lower bound by comparing time-ordered local
searches with finite independent trees. When one edge of a potential blocking
triple is rejected, the search can skip the rest of that triple. The upper
bound uses pairs of early edges that obstruct two late edges in the same
square. Adaptive tests control how often a large collection of potential
late edges escapes every obstruction. The constructions are assembled in
[`from_executions`](../../lean/lean-4.34.1/Response/Cube/Link.lean).
The theorem `uniform_order` transfers the estimates from permutation
inspection to the successive uniform law by equating probabilities for
every terminal event.

## Prior work and provenance

- Johnson and Pinto introduced this process and proved the lower bound
  $\Omega(2^d d^{2/3})$ with high probability by counting edges that are
  last in none of their incident squares. Their Conjecture 4 predicts both
  sides at the scale displayed above. [Johnson–Pinto, Theorem 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i4p32/pdf#page=4) · [arXiv v2, Conjecture 4](https://arxiv.org/pdf/1804.09029v2#page=8)
- The four-uniform hypergraph of cube squares has degree $d-1$ and
  $d2^{d-1}$ vertices. Its degree is below Bennett and Bohman's polynomial
  degree requirement and Araujo's polylogarithmic degree requirement for
  the linear case. Three coordinate directions at one vertex give a
  three-square cycle, precluding the large-girth hypothesis of Nie and
  Verstraëte. Their regular hypertree equations supply the ideal root
  calculation in the paper. [Bennett–Bohman, Theorem 1.1](https://arxiv.org/pdf/1308.3732v5#page=3) · [Araujo, Theorem 7.1](https://www.maxwell.vrac.puc-rio.br/45389/45389.PDF#page=74) · [Nie–Verstraëte, Theorem 4 and Lemma 15](https://arxiv.org/abs/2005.00064v2)
- Picollelli used a common-neighbor obstruction to bound degrees in the
  complete-graph $C_4$-free process. In the cube, a pair of neighbors of a
  vertex has only one other possible common neighbor, so the proof builds
  its conditional obstruction estimate by exploiting the geometry of
  individual squares. [Picollelli, §2.3](https://arxiv.org/pdf/1010.5208v1#page=5)

The December 15, 2026 QRS release contains both the earlier paper and the
same Lean endpoint. The December 21 Hexagon revision lists **CHAN TIN PING**
as the sole author and describes the existing Lean proof reused here.
Chan Tin Ping initiated the
research programme and contributed to its conceptual framework and query
formulation. ChatGPT and Codex developed the mathematical arguments, Lean
formalization and manuscript. Hexagon records primarily AI-generated text and
reports “no parts” for human understanding. [First QRS release](https://github.com/ChanTinPing/QRS/tree/e3a21c59f07c6683a72cd44319a7de598ff9e266/papers/cube) · [Hexagon v1 provenance](https://hexagonmath.org/2612.05240v1)

## Verification

From the repository root with the pinned Lean toolchain and Mathlib cache,
build the Solution and inspect the endpoint's axioms.

```sh
lake build +Palomar.Cube.Solution
lake env lean --stdin <<'LEAN'
import Palomar.Cube.Solution
#check (Response.Cube.Sequential.johnson_pinto_steps : Response.Cube.Sequential.JohnsonPintoSteps)
#print axioms Response.Cube.Sequential.johnson_pinto_steps
LEAN
```

The existing Lean 4.37.1 audit built the endpoint and facade across 136
project modules. It reported only `propext`, `Classical.choice` and
`Quot.sound` for the stepwise endpoint and the two cycle-equivalence
theorems. [QRS audit](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/lean/lean-4.34.1/proofs/cube-4.37.1/README.md)

Use the repository root as the Lake project with
`Palomar/Cube/formalization.yaml` and `Palomar/Cube/comparator.json`.
The historical checks apply to their recorded source revisions. Exact-SHA
Comparator and official full-preflight results belong in the
[verification guide](../../docs/palomar/README.md#verification-records). The repository's
[license scope](../../LICENSE-SCOPE.md) covers the entire formalization snapshot. The Hexagon
paper is licensed CC BY 4.0.

# What survives random triangle removal?

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator](comparator.json) · [Metadata](formalization.yaml)

The paper has one comparison with 14 targets. The same random process
can look different depending on how much of its terminal graph is observed.

| Part | Targets | Observable |
| --- | ---: | --- |
| [Maximum codegree](#maximum-codegree) | 1 | The largest common neighbourhood of a pair of vertices |
| [Critical sampling](../TriangleSampling/README.md) | 9 | The labelled graph induced on a sample, including the known-host tests |
| [Whole graph](../TriangleWhole/README.md) | 4 | A centred four-cycle statistic and total variation at matched edge counts |

The linked guides specify the ranges proved in Lean. In particular, the
sampling comparison excludes the paper's additional size-lifting argument
and its sharper 3-core threshold.

## Maximum codegree

Start from the complete graph on $n$ labelled vertices. Uniformly choose
one of the current triangles, remove its three edges and repeat until
the graph is triangle-free. The largest number of neighbours that two
distinct vertices have in common, divided by $\log n/\log\log n$,
converges in probability to $2$. This is Theorem 3 on page 2 of the
published preprint. [Hexagon 2612.05250v1](https://hexagonmath.org/abs/2612.05250v1)

| Paper statement | Lean declaration | Correspondence |
| --- | --- | --- |
| Theorem 3, Maximum codegree | `JSP960.BookJointSurvival.Timeline.uniformDeletion_max_common_neighbours` | For every real `ε > 0`, the probability of absolute error at least `ε` tends to zero as the natural number of vertices tends to infinity. |

The graph is represented by a list of edges in increasing endpoint order.
The finite recursion averages over exactly the triangles still present.
The initial edge count is sufficient fuel. Each legal selection removes
three distinct edges, and the recursion evaluates the terminal graph
as soon as the triangle set is empty. The maximum is over two-element
anchor sets and is zero when the collection of pairs is empty. Lean's
totalized real division defines the normalized expression for small
values of $n$, which do not affect the limit.

The proof uses a uniform priority order for the same terminal law.
A pair with at least $k$ common neighbours gives a book consisting
of its $2k$ required edges. At $k\sim c\log n/\log\log n$ the expected
book count on a common good event is $n^{2-c+o(1)}$. The upper threshold
uses the first moment. The lower threshold uses relative survival
bounds for pairs of books and treats coincident and distinct anchors
separately in the second moment. [Paper, §7 and Parts K–M](https://hexagonmath.org/pdf/2612.05250v1#page=9) · [Original endpoint](../../lean/lean-4.19.0/Sources/BookJointSurvivalUniformDeletionTheorem.lean)

Bohman, Frieze and Lubetzky established the terminal edge-count exponent
and early trajectory estimates for the same process. Keevash and the
OpenAI preprint obtain the sharp total edge count. An's Theorems 1 and 2
give sharp survival for fixed patterns and a Poisson limit for the
codegrees of a fixed-size sample. The maximum probes growing books
and rare tails over all vertex pairs. No priority claim is made.
[Bohman–Frieze–Lubetzky](https://arxiv.org/abs/1203.4223v3) · [Keevash](https://arxiv.org/abs/2610.20414v1) · [OpenAI preprint](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Sharp-Terminal-Leave-in-Random-Triangle-Removal-September-25-2026) · [An](https://github.com/dawncx0825/JSP000960-triangle-removal/blob/d2ec5e3174cdbe4335d0c22c27fd75aff7af312b/paper/terminal-structure-revised.tex)

The Hexagon manuscript cites the original proof at a fixed QRS revision.
QRS records a prior strict Lean 4.37.1 replay and an axiom check of this
endpoint. The recording is evidence for the referenced proof sources.
The maximum-codegree theorem uses `propext`, `Classical.choice` and
`Quot.sound`. The shared verification guide identifies the exact commit
and the checks performed for all 14 declarations.
[Historical replay](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/lean/lean-4.19.0/checks/lean-4.37.1-first-root/README.md) · [Verification records](../../docs/palomar/README.md#verification-records)

Chan Tin Ping initiated the research programme and proposed the comparison
across observation scales. ChatGPT and Codex developed the arguments,
formalization and manuscript. The Hexagon record discloses the level of
human review. The Lean code is Apache-2.0 under the repository's licence
notice. Hexagon publishes the preprint under CC BY 4.0.
[Repository licence](../../LICENSE-SCOPE.md) · [Hexagon provenance](https://hexagonmath.org/abs/2612.05250v1)

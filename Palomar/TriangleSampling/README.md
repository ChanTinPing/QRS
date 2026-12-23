# Critical sampling after random triangle removal

[Triangle-removal paper](../Triangle/README.md) · [Shared Challenge](../Triangle/Challenge.lean) · [Proofs for this part](Solution.lean) · [Comparator](../Triangle/comparator.json) · [Metadata](../Triangle/formalization.yaml)

Start from the complete graph on $n$ vertices, repeatedly choose a
current triangle uniformly and remove its three edges. Let $G$ be the
terminal graph and $q$ its realized edge density. Order a uniform
$k$-element subset of its vertices uniformly and independently, then
retain the induced adjacency on the resulting positions. The reference
has independent Bernoulli-$q$ edges on those positions conditioned on
triangle-freeness. The comparison uses the same realized host on both
sides, so the reference density is $q$ even when the sample size is
deterministic. The position labels remain visible and the host vertex
identities are hidden. [Hexagon v1, Theorem 2](https://hexagonmath.org/pdf/2612.05250v1#page=2) · [Manuscript, What sampling preserves](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/triangle-removal/standalone/manuscript-body.tex#L96)

## Statement mapping

| Compared declaration | Statement and scope |
| --- | --- |
| `annealed_tuned` | Annealed total variation tends to zero at the realized-density size $\lfloor q^{-1}+t n^{1/3}\rfloor_+$ for each fixed real $t$. It compares probabilities uniformly over all events on the finite canvas that records the sample size and adjacency. |
| `annealed_nominal` | The analogous annealed comparison at the deterministic size $\lfloor\sqrt{2n}+t n^{1/3}\rfloor_+$ for each fixed $t$. |
| `annealed_growing` | Annealed comparison uniform in both the canvas event and every deterministic integer size at most $R_n=\lfloor\sqrt{2n}+n^{1/3+1/10240}/8\rfloor_+$. |
| `tuned_quenched` | At the realized-density critical size, the conditional total variation exceeds any fixed $\varepsilon>0$ with probability tending to zero over terminal hosts. |
| `nominal_quenched` | At the deterministic critical size, the terminal host admits both laws and their conditional event distance is at most $\varepsilon$ with probability tending to one. |
| `growing_quenched` | With probability tending to one, the terminal host admits both laws and satisfies the conditional event bound simultaneously for all $k\le R_n$. |
| `growing_masks_quenched` | The same simultaneous guarantee for every size through $R_n$ and every prescribed mask of unordered pairs. The reference conditions only on triangles whose three pairs all belong to the mask. |
| `supercritical_37` | At $k=\lfloor 3.7/q\rfloor_+$ the conditional total variation is at least $1-\varepsilon$ with probability tending to one. |
| `supercritical_above_four` | The same separation at $k=\lfloor c/q\rfloor_+$ for each fixed real $c>4$. |

All nine compared declarations are in `Palomar.TriangleSampling`.
The original annealed proofs use `JSP960.CriticalQuery.FixedSample`. Event
distance is the supremum of absolute probability differences over all
events, equal to half the sum of absolute atom-mass differences on a
finite set. The uniform bound for prescribed masks concerns one
conditional law per mask and can hold simultaneously for those laws.
It makes no assertion about a protocol that selects its next pair from
answers already revealed.

The Challenge defines the successive uniform deletion average directly.
The host graph uses edges ordered by endpoint and the sample observation
uses positions, recording both orientations of a true adjacency. The
canvas has a separate empty option for an inadmissible sample size. The
reference uses the product Bernoulli weights for two-vertex pairs and
normalizes them on the admissible event. Its product space may carry
extra independent coordinates that the graph readout does not use. In the
nominal, growing and separation statements, good hosts explicitly
require a sample that fits and $0<q<1$. In the tuned comparison both
laws put all mass on `none` if the order is zero, the sample exceeds the
order or the density falls outside $(0,1)$. Their distance is then zero.
The paper clips sizes to $[0,n]$ and sets the tuned size to zero at
$q=0$. The paper's high-probability validity estimate justifies ignoring
these exceptional hosts in the limit. The `tuned_quenched` statement
does not itself establish that estimate. [Finite-size conventions](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/triangle-removal/standalone/triangle-removal.tex#L69-L74)

The original proofs use the priority order representation of the
deletion process. Existing exact-law identities transport its host
events to literal successive uniform deletions in the Solution. The
four historical modules also contain stronger or alternative outputs,
including rank-level statements that serve as proof input here.
[Original endpoint index](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/lean/lean-4.19.0/README.md#coverage-in-the-original-verification-records)

## Difference from the paper

Theorem 2 on Hexagon combines the two fixed critical windows with
separation for all $c\ge3.7$. The compared separation declarations cover
$c=3.7$ and $c>4$. The paper fills $(3.7,4]$ by restricting a larger
ordered sample to its first $\lfloor 3.7/q\rfloor_+$ positions and
lower-bounding the larger reference's triangle-free probability with
Harris's inequality. This additional size-lifting argument has no
compared declaration here. A separate written 3-core support test
improves the threshold to $c>c_2\approx 3.588047$. The Lean comparison contains
no 3-core endpoint. The polynomial cap and the prescribed-mask theorem
come from the original growing-window Lean module. Larger written
windows, colored sampling laws and adaptive observation protocols are
outside this comparison. [Hexagon v1, Theorem 2 and proof discussion](https://hexagonmath.org/abs/2612.05250v1) · [Size-lifting argument](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/papers/triangle-removal/standalone/manuscript-body.tex#L151)

## Prior work and provenance

Bohman, Frieze and Lubetzky established the terminal edge-count exponent
for this process. Keevash and the OpenAI preprint established the sharp
edge count. An gives sharp survival probabilities for prescribed copies
of fixed triangle-free patterns and related fixed-order structure. The
comparison here concerns the entire adjacency of a growing sample
conditional on the host. Jenssen, Perkins, Potukuchi and Simkin study
sampling and counting for the static triangle-free-conditioned law,
including algorithmic questions near density $k^{-1/2}$. Here the
reference is matched to a dynamic host at sample density of order
$k^{-1}$. [Bohman–Frieze–Lubetzky](https://arxiv.org/abs/1203.4223v3) · [Keevash](https://arxiv.org/abs/2610.20414v1) · [OpenAI preprint](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Sharp-Terminal-Leave-in-Random-Triangle-Removal-September-25-2026) · [An](https://github.com/dawncx0825/JSP000960-triangle-removal/blob/d2ec5e3174cdbe4335d0c22c27fd75aff7af312b/paper/terminal-structure-revised.tex) · [Jenssen–Perkins–Potukuchi–Simkin](https://arxiv.org/abs/2410.22951v1)

Chan Tin Ping initiated the project and proposed comparing observation
scales. ChatGPT and Codex contributed mathematical arguments, Lean
formalization and writing. Hexagon records the author contributions and
review scope. The Lean code is Apache-2.0 under the repository licence
notice. [Hexagon provenance](https://hexagonmath.org/abs/2612.05250v1) · [Lean licence](../../LICENSE-SCOPE.md)

The standalone Challenge elaborates under Lean 4.37.1. The statement
module gives the same sampling laws. The solution connects their mass
tables and event probabilities to the preserved definitions before
applying the original theorems. [Statement module](Statement.lean) · [Proof bridge](Solution.lean)

The Solution imports the preserved proof sources and requires a fresh check and
Comparator run in the root project. Historical Lean 4.19 proof records
cover the original endpoints. [Original verification scope](https://github.com/ChanTinPing/QRS/blob/2b7778a4ba12237683a0682e8395ad7beaf8b11a/lean/lean-4.19.0/README.md) · [Verification records](../../docs/palomar/README.md#verification-records)

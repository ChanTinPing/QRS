# Query–Response Systems (QRS)

[中文](README.zh-CN.md)

[Lean 4.37.1 statement index](docs/palomar/README.md) · [Verification records](docs/palomar/ACCEPTANCE.md)

Start with the complete graph on $n$ vertices. At each step, choose a triangle uniformly at random and delete its three edges. Stop when no triangles remain.

**Can we predict what the final graph will look like?**

Consider the graph at a step when at least one triangle remains.

**Query.** How many triangles are there now? Call this number $T$.

**Response.** If we take one more random step, how many triangles will disappear on average?

Knowing $T$ alone is not enough. When we delete the three edges of a triangle, every other triangle that shares an edge with it disappears too.

So we add a second query. How many pairs of triangles share an edge? Call this number $P$, counting each pair once.

Using both answers, we calculate that the expected number of triangles lost in the next step is

$$
\boxed{1+\frac{2P}{T}}.
$$

But the deletion also changes $P$. To calculate the response of $P$, we need to ask about more complex structures in the graph.

**Each new query may tell us how one quantity changes, but now we need to know how the new quantity itself changes. Will we eventually need to keep track of the entire graph?**

One approach is to allow some error in the responses. If we can control [how errors arise and propagate](papers/qrs/qrs.pdf#page=5), a finite set of queries may suffice to track the system as it evolves. Even after many random steps, our predictions for the final outcome can still be asymptotically exact.

In the [triangle-removal problem](papers/triangle-removal/triangle-removal.pdf), we track a collection of local graph structures and their responses. We prove that even when we sample $\lfloor\sqrt{2n}\rfloor$ vertices uniformly at random from the final graph and observe **every edge among them**, a simple random graph model gives an asymptotically exact description of their joint distribution. The model needs only the edge density of the final graph. Include each possible edge independently with that probability, then condition on the absence of triangles.

**Queries and responses are central to this collection of results.** We went a step further and abstracted these ideas into Query–Response Systems (QRS), for which we proved a series of general theorems. These theorems deepen our understanding of the [mathematical structures shared by different problems](papers/qrs/attachments/APPLICATIONS.md) and simplify some of our proofs. In random 3-SAT, for example, we reduce the proof that certain errors cannot grow to a geometric projection argument.

[Query–Response Systems (PDF)](papers/qrs/qrs.pdf) · [Lean verification](papers/qrs/attachments/VERIFICATION.md#verification-index)

## Eight problems

The first four problems concern random satisfiability and graph colouring. The next three ask what remains when a random greedy process stops. The eighth asks how temperature affects order in a disordered spin system.

### The random 3-SAT threshold

- **Question.** On $n$ Boolean variables, choose $\lfloor\alpha n\rfloor$ independent clauses. Each uses a uniform triple of distinct variables with independent fair signs. At what density $\alpha$ does satisfiability disappear?
- **Our result.** We prove a lower bound matching the known upper bound. The threshold is the density at which the survey-propagation complexity vanishes, approximately $4.266784294$. At fixed densities strictly below or above this value, the probability of satisfiability tends to one or zero, respectively. We verify both conclusions in Lean for the original model.
- **Key idea.** At the predicted threshold, we plant auxiliary warnings to construct an assignment violating a vanishing fraction of clauses. After erasing the warnings, we use analytic estimates and numerical certificates to show that no calibrated observation of a warning yields a positive net information gain. This transfers the vanishing violation fraction to the ordinary random model. [Panchenko’s Proposition 5.1](https://arxiv.org/pdf/2611.35973#page=10) then gives satisfiability with high probability at every strictly lower density.
- **Related work.** [Mertens, Mézard and Zecchina](https://arxiv.org/abs/cs/0309020) predicted the survey-propagation zero. [Carenini](https://eccc.weizmann.ac.il/report/2026/229/) proved threshold existence. [OpenAI #235](https://github.com/openai/math/blob/main/lean/docs/235.md) proved computability for 3-SAT. [Panchenko](https://arxiv.org/abs/2611.35973) characterized the threshold by the zero set of the full Mézard–Parisi variational formula, without identifying it with the single-level survey-propagation zero. [Achlioptas and Vorobyev (v2)](https://arxiv.org/html/2611.40512v2#S2) proved the corresponding upper bound. Their [subsequent paper](https://arxiv.org/abs/2612.21251) determines the random $k$-SAT threshold for every fixed $k\ge3$ and gives the same value for $k=3$.

[The exact threshold for random 3-SAT (PDF)](papers/sat3/sat3.pdf) · [Lean verification](papers/sat3/attachments/VERIFICATION.md)

### The colourability threshold for sparse Erdős–Rényi random graphs

- **Question.** In the Erdős–Rényi model $G(n,d/n)$, each pair of vertices is joined independently with probability $d/n$. For which fixed $d$ can we colour the graph with $k$ colours so that adjacent vertices differ?
- **Our result.** For each sufficiently large fixed $k$, we prove that the variational upper bound is exact and identify the threshold as the unique zero of the score on the small-mean fixed-point branch in a specified interval. For fixed $d$ strictly below or above this value, the probability of $k$-colourability tends to one or zero, respectively.
- **Key idea.** To prove colourability below the bound, we compare two sets of colouring messages on the same random neighbourhood tree. Their mutual information conditional on the tree controls the error in the second-moment estimate. Even a tiny fixed additive error would leave a gap near the threshold.
- **Related work.** [Carenini](https://arxiv.org/abs/2611.21665) and [Aronow and Lopatto](https://hexagonmath.org/2610.00608v1) established existence for every fixed $k\ge3$, without determining the threshold's value. [Ayre, Coja-Oghlan and Greenhill](https://arxiv.org/pdf/1812.09691#page=3) gave the variational upper bound. [Liu](https://hexagonmath.org/pdf/2612.02289v1#page=29) gave another variational characterization and proved computability.

[The exact Erdős–Rényi colourability threshold from a single fixed-point branch (PDF)](papers/er/erdos-renyi.pdf) · [Lean verification](papers/er/attachments/VERIFICATION.md)

### The Zigzag Conjecture for the chromatic number of random graphs

- **Question.** In $G(n,1/2)$, each pair of vertices is joined independently with probability $1/2$. How narrow an interval can contain the chromatic number with high probability?
- **Our result.** We prove the [Zigzag Conjecture (Conjecture 10 in Heckel and Riordan)](https://arxiv.org/pdf/2103.14014#page=8). There are deterministic intervals of length $n^{\lambda(n)+o(1)}$ that contain the chromatic number with high probability. The exponent $\lambda(n)$ has liminf $1/4$ and limsup $1/2$. For any fixed $\varepsilon>0$, even the best interval of length $n^{\lambda(n)-\varepsilon}$ captures vanishing probability.
- **Key idea.** Each colour class is an independent set. Large independent sets of two consecutive sizes can both contribute to fluctuations. We count collections of pairwise disjoint sets, weight them by estimates of how many ways the remaining vertices can be coloured, and analyse how this weighted sum fluctuates.
- **Related work.** The [Howe–Huffman–Kohlmeyer–Kruer preprint](https://hexagonmath.org/2611.00582v1) gives the full-sequence $n^{1/4-\varepsilon}$ anti-concentration bound for fixed $0<\varepsilon<1/4$. Its [§§4–5](https://hexagonmath.org/pdf/2611.00582v1#page=11) compare chromatic fluctuations with counts of independent sets of one or two sizes in parts of the parameter range.

[The zigzag of chromatic fluctuations in the dense random graph (PDF)](papers/zigzag/zigzag.pdf) · [Lean verification](lean/lean-4.34.1/proofs/zigzag/REPLAY.md)

### The chromatic number of random regular graphs

- **Question.** In a uniform simple graph on $n$ labelled vertices, each of degree $d$, how many colours are needed?
- **Our result.** For every sufficiently large fixed $d$, one computable integer gives the chromatic number with high probability, along all orders $n$ with $nd$ even.
- **Key idea.** For a fixed number of colours $k$, we locate the only degree that earlier bounds might leave undecided. The colours ruled out by neighbours give a scalar test that we prove never vanishes. A negative sign rules out $k$-colourability by earlier work. For a positive sign, we retain configurations whose remaining conflicts form a forest, so the colouring can be completed one tree at a time. A second-moment argument and small-subgraph conditioning show that such configurations exist with high probability.
- **Related work.** For each sufficiently large colour count, [Coja-Oghlan, Efthymiou and Hetterich](https://arxiv.org/pdf/1308.4287) left at most one degree undecided. [Ayre, Coja-Oghlan and Greenhill](https://arxiv.org/pdf/1812.09691#page=2) gave a test for noncolourability. The scalar recursion and its complexity appear in the cavity calculation of [Krzakala, Pagnani and Weigt](https://arxiv.org/pdf/cond-mat/0403725#page=9).

[The chromatic number of random regular graphs at every sufficiently large fixed degree (PDF)](papers/regular/regular.pdf) · [Lean verification](papers/regular/attachments/VERIFICATION.md)

### Random triangle removal and the structure of the terminal graph

- **Question.** Starting with a complete graph on $n$ vertices, repeatedly remove the three edges of a uniformly chosen triangle. What does the graph look like when no triangle remains?
- **Our result.** At the critical scale, the sample resembles a graph drawn with independent edges and conditioned to contain no triangles. The **whole terminal graph**, however, is distinguishable even from a uniform triangle-free graph with the same edge count and degree parities. More precisely, fix the actual terminal graph $H$ and write $q$ for its edge density. For fixed $t$, sample $r=\lfloor\sqrt{2n}+t n^{1/3}\rfloor$ vertices uniformly without replacement from $H$, labelling them by draw order only. The total variation distance between the conditional induced-graph law and $G(r,q)$ conditioned on triangle-freeness tends to zero in probability. The largest number of common neighbours of a pair is asymptotic to $2\log n/\log\log n$ in probability.
- **Key idea.** For a sample, we compare the edges revealed during exploration, then incorporate the entire induced graph on the unvisited vertices. For the full graph, we subtract the observed edge density from each edge indicator, multiply around each four-cycle and sum over all such cycles. We combine this statistic with a switching estimate at fixed edge count to prove that the overlap of the two distributions tends to zero.
- **Related work.** [OpenAI](https://github.com/openai/math/tree/main/preprints/The-Sharp-Terminal-Leave-in-Random-Triangle-Removal-September-25-2026) and [Keevash](https://arxiv.org/abs/2610.20414) determined the leading edge count $n^{3/2}/(2\sqrt2)$; the results above concern the structure of the terminal graph.

[What survives random triangle removal? (PDF)](papers/triangle-removal/triangle-removal.pdf) · [Lean verification](VERIFICATION.md#triangle-removal-lean-419)

### The sum-free process on even cyclic groups

- **Question.** Starting from the empty set modulo $2n$, choose uniformly at each step among the unused residues that keep $a+b=c$ impossible, even with repeated entries. Add the chosen residue and stop when none is eligible. How large is the final set?
- **Our result.** Its size divided by $\sqrt{n\log n}$ converges in probability to $\sqrt{2/3}$.
- **Key idea.** We use traces of even powers of the normalised conflict matrix to estimate how fast legal choices disappear. Near the end, when a pair of elements could jointly block a candidate, we interleave the two searches in time order. Once we rule out one member, we stop testing that pair. This bounds the remaining additions by a lower-order term.
- **Related work.** [Bennett](https://arxiv.org/pdf/1502.01644v2#page=3) proved a lower bound with constant $1/6$ and predicted the sharp constant for this process in [Conjecture 3.1](https://arxiv.org/pdf/1502.01644v2#page=7).

[The terminal size of the random greedy sum-free process on an even cyclic group (PDF)](papers/sumfree/bennett.pdf) · [Lean verification](VERIFICATION.md#greedy-processes)

### The square-free process on the hypercube

- **Question.** The $Q_2$-free process starts with all vertices and no edges of the $d$-dimensional hypercube $Q_d$. At each step, add a uniformly chosen missing edge whose addition creates no four-cycle. Stop when no such edge remains. How many edges remain at termination?
- **Our result.** With high probability the final count has order $2^d d^{2/3}(\log d)^{1/3}$.
- **Key idea.** For the lower bound, we control how many edges we must examine to decide whether an early edge enters and compare the search with a tree of independent copies. Two late edges at a vertex cannot both enter if the other two sides of their square entered early. For the upper bound, we show that the probability of a large set of late edges at that vertex escaping every such obstruction is exponentially small.
- **Related work.** [Johnson and Pinto](https://arxiv.org/pdf/1804.09029#page=4) proved a lower bound of order $2^d d^{2/3}$ and predicted the order above in [Conjecture 4](https://arxiv.org/pdf/1804.09029#page=8).

[The final size of the square-free process on the hypercube (PDF)](papers/cube/cube.pdf) · [Lean verification](papers/cube/VERIFICATION.md)

### Low-temperature order in a long-range spin glass

- **Question.** On a line or ring, each pair of spins at distance $r$ has an independent centred Gaussian coupling of standard deviation $r^{-\sigma}$, with $1/2<\sigma<1$. Draw two configurations $s,t$ independently at the same couplings and zero external field. For their overlap $q=L^{-1}\sum_i s_i t_i$, does the mean of $q^2$ stay bounded away from zero at low positive temperature as $L$ grows?
- **Our result.** At sufficiently high temperature the mean of $q^2$ is at most $2/L$. It tends to one uniformly in $L$ as the temperature falls to zero. On the infinite line, at each sufficiently low positive temperature, a deterministic nested exhaustion gives almost sure sign oscillations of the magnetisation at every site with the plus exterior. For i.i.d. centred variables of finite positive variance before distance weighting, the mean of $q^2$ tends to one as $L$ tends to infinity and temperature falls to zero. At sufficiently low positive temperature weak uniqueness fails even without symmetry.
- **Key idea.** We isolate a Gaussian field from the couplings between two blocks. The overlap of the resulting vectors is the product of the two block overlaps. We bound its negative part and let the number of subintervals grow with the block length so that the errors sum to a bound independent of $L$.
- **Related work.** [Kotliar, Anderson and Stein](https://doi.org/10.1103/PhysRevB.27.602) predicted a positive-temperature transition in this range. [Read](https://arxiv.org/pdf/1709.05270v3#page=1) describes the centred Gaussian model and its periodic version.

[Low-temperature order in one-dimensional spin glasses with power-law interactions (PDF)](papers/spin-glass/spin-glass.pdf) · [Lean verification](papers/spin-glass/attachments/VERIFICATION.md) · [Formula index](papers/spin-glass/attachments/FORMALIZATION.md)

## Papers and verification

The [paper index](papers/README.md) links to the LaTeX sources and supplementary files for all nine papers. The guide to [shared proof techniques](papers/shared/README.md) shows how the same arguments recur across problems.

The [Lean verification guide](VERIFICATION.md) covers [verification and replay status by paper](VERIFICATION.md#coverage) and [which versions of Lean and Mathlib to use](VERIFICATION.md#toolchain-policy).

The [Palomar comparison project](docs/palomar/README.md) groups the selected
QRS theory and eight applications by result. Each entry has a self-contained
statement, a separate proof module, source metadata and a comparison file.
Run the commands from the repository root. The [status by entry](docs/palomar/ACCEPTANCE.md)
separates local checks from official verification and registration.

## Authors and AI contributions

The manuscripts in this revision on long-range spin glasses, Erdős–Rényi
colouring, regular graph colouring, triangle removal, sum-free sets and the
hypercube list **CHAN TIN PING** as sole author. Their first pages describe
Chan's contributions to the research programme and credit ChatGPT and Codex
for mathematical arguments, Lean formalization and writing.

The QRS theory, random 3-SAT and Zigzag manuscripts in this revision have
the byline **ChatGPT and CHAN TIN PING**. The [Hexagon version of Zigzag](https://hexagonmath.org/2612.04864v1)
has a separate contributor record. Each paper's attribution refers to its
specific version.

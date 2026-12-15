# The intermediate range with integer rounding

Fix $\delta>0$ with $\delta\le0.001$ and $100e^2\delta\le0.05$. For all sufficiently large $k$, for every full degree $d$ with $|(2k-1)\log k-d-1|\le1/500$, there is a tolerance $\varepsilon>0$ such that for all sufficiently large $N$ the following estimate holds. The order of the quantifiers allows $N$ to depend on both $k$ and $d$.

Let $V$ have $N$ vertices, and let $v:I\times\{0,1\}\to V$ list every vertex exactly $d$ times. Take any family of pairs of colourings, and write $x_{ij}=kN_{ij}/N$ for the measured overlap of each pair. Suppose that

* each row and column sum differs from one by at most $\varepsilon$,
* some entry is at least $\delta$,
* some row has all entries at most $1-\delta$.

Then under a uniform shuffle of the slots, the expected number of members proper in both coordinates is bounded by $\exp(0.62N/k)$. This is [ordinary_middle](../../../lean/lean-4.34.1/Response/Regular/OrdinaryMiddle.lean). In particular one need not assume that $k$ divides $N$ or that all pairs in the family have the same type.

## Uniformity over types

A sequence of probability tables on a fixed finite alphabet has a coordinatewise convergent subsequence. For tolerances $1/(n+1)$ tending to zero, the rescaled limit has unit row and column sums. The two conditions about individual entries are closed by finiteness of the index sets. The legal mass is strictly positive at the limit. The entropy is continuous even when some entries vanish by continuity of $x\log x$ at zero. Therefore a failure of the uniform rate bound $0.61/k$ for every tolerance would contradict [the exact balanced bound](ORDINARY.md) of $0.606/k$.

There are at most $(N+1)^{k^2}$ histograms. Each contributes at most $(Nd+1)^{k^2}\exp(0.61N/k)$. For fixed $k,d$ the product of the polynomial factors fits in $\exp(0.01N/k)$ eventually. The [finite grouping lemma](../../../lean/lean-4.34.1/Response/Regular/Classify.lean) works also for a family indexed by extra marks or other data and permits empty types.

## Transfer to a restricted count

[intermediate_transfer](../../../lean/lean-4.34.1/Response/Regular/IntermediateTransfer.lean) also verifies the following implication. For each realization, use an incidence table $W$ from counted objects to the above paired extensions. Suppose every counted unit has total extension weight at least $\exp(0.65N/k)$ and the weight arriving at any extension pair is bounded by $\exp(0.01N/k)$ times its properness indicator. Summing once in each direction and then over all shuffles gives an expected count bounded by $\exp(-0.02N/k)$.

The preceding ordinary-colouring estimate is unconditional under the stated overlap and regularity hypotheses. The last implication still needs the incidence estimates, including the planted restrictions and reverse multiplicity from [Warning I §§4–6](WARNING-REDUCTION.md), to apply to the warning observable.
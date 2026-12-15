# Ordinary extension pairs in the middle range

In this note $d$ is the full degree. Use the fixed band
$$
 |(2k-1)\log k-d-1|\le 1/500.
$$
It contains every degree sequence in the critical window of [Warning I](WARNING-REDUCTION.md) for all sufficiently large $k$.

## A finite pairing count

Let $V$ be the vertex set and $I$ the set of pairs of slots. In an arbitrary ordering $v:I\times\{0,1\}\to V$, each vertex occurs exactly $d$ times. Write $N=|V|$. Shuffle the slots uniformly and match consecutive endpoints within pairs. Let $\mathcal A$ be any finite family of paired assignments, each with the same empirical law $p$ on colour pairs. The socket law is then also $p$, since every vertex contributes exactly $d$ slots. Write
$$
 L_{ij}=1-\sum_b p_{ib}-\sum_a p_{aj}+p_{ij}.
$$
When all $L_{ij}$ are positive, the expected number of members proper in both coordinates is bounded by
$$
 (Nd+1)^{k^2}\exp\left[N\left(H(p)+\frac d2\sum_{ij}p_{ij}\log L_{ij}\right)\right].
$$
[ordinary_pair_bound](../../../lean/lean-4.34.1/Response/Regular/OrdinaryPairBound.lean) obtains this from the [common shuffling theorem](../../../lean/lean-4.34.1/Response/ER/ExtensionPairs.lean), with one group of vertices and zero allowed clashes. Send its exponential penalty to infinity to remove the additive error in each logarithm. This estimate permits zero cells in $p$.

## Balanced middle types

If $x_{ij}=kp_{ij}$ has unit row and column sums, then $L_{ij}=(k-2+x_{ij})/k$. Expanding the preceding exponent per vertex gives
$$
 2s_* + \frac1k\sum_i G_0(x_i),\qquad
 s_*=\log k+\frac d2\log((k-1)/k).
$$
[The exact identity](../../../lean/lean-4.34.1/Response/Regular/CellExponent.lean) treats $x_{ij}=0$ separately. The annealed estimate yields $0.498\le ks_*\le0.503$ throughout the band, eventually. The lower bound and the elementary degree estimates verify the window hypotheses for [the common overlap gap](../../shared/overlap.md).

For fixed $0<\delta\le0.001$ with $100e^2\delta\le0.05$, require some entry at least $\delta$ and some row with every entry at most $1-\delta$. The row contribution is at most $-0.4/k$ for large $k$. Thus **balanced_pairs** replaces the exponent per vertex in the finite bound by $0.606/k$, uniformly in the numbers of vertices and pairs once $k$ is large. This bound is positive. The graph argument still needs the entropy saved by extension multiplicity, as well as control of rounding and of the other overlap regions.
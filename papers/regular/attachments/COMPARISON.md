# An unconditional port comparison in the growing-colour limit

Here the input count of a word is $d=n+1$. Consider a fixed point in the original bracket. For every fixed $C$, simultaneously for every integer $n$ with $|n-2k\log k|\le C\log k$ and every sufficiently large colour count $k$, **all** couplings of the two valid planted words satisfying $\mathcal F\ge0$ obey
$$
 D_1\le544D_0+15\,000\,000 E.
$$
There is no additive error and no hypothesis that the port masses be positive. In fact [comparison_limit](../../../lean/lean-4.34.1/Response/Regular/ComparisonLimit.lean) works along any family with $k\to\infty$ and $n/k-2\log k\to0$. The theorem [uniform_comparison](../../../lean/lean-4.34.1/Response/Regular/ComparisonLimit.lean) specializes this statement to the simultaneous quantifiers above. The port table need only be the averaged empirical table of the coupling. This step does not use reversal symmetry. Divergences in [PortComparison](../../../lean/lean-4.34.1/Response/Regular/PortComparison.lean) are written as sums of nonnegative scalar costs, equivalent to relative entropy for probability laws.

## Verifying the parameters

Use the notation in [the finite comparison](COUPLING.md). Let $M,N$ denote the two upper bounds from the hard-centre slices. They satisfy
$$
 k^2M/d\to1,\qquad k^4N/d^2\to1.
$$
For instance $k^2 M/d$ is
$$
 \frac{k^4(1-2p)^d}{kZ_d}\frac{1-p}{1-2p}.
$$
For $N$ replace the first numerator by $k^6(1-3p)^d$ and the last ratio by $((1-p)/(1-3p))^2$. The moving power and occupancy limits give the result. See [MomentScale](../../../lean/lean-4.34.1/Response/Regular/MomentScale.lean).

Under the reference law, each hard centre has probability $(1-Y_d/Z_d)/k$ and the wildcard has probability $Y_d/Z_d$. [CentreLaw](../../../lean/lean-4.34.1/Response/Regular/CentreLaw.lean) derives these masses from valid words. For both centres and output letters, after multiplication by $k$ the hard probabilities tend to $1$ and the wildcard probability tends to $1/2$. Thus the ratio between corresponding single-letter probabilities in either direction is eventually at most $4/3$. This gives the factor two comparison for pairs, a lower bound $v=1/(16k^2)$ for every paired output cell and a single-centre cap $u=2/k$. See [Balance](../../../lean/lean-4.34.1/Response/Regular/Balance.lean) and [CellBounds](../../../lean/lean-4.34.1/Response/Regular/CellBounds.lean).

Set $L=(\log k)/2$ and $B=6\log k$. Then $e^{-B}\le q^2v^2$ eventually. In the moment bound of [COUPLING](COUPLING.md),
$$
 kd^2R=64+32kN+\frac{4k(N+M)}{\log k}+4\sqrt{k}\, kM^2\longrightarrow72.
$$
Indeed $kM/\log k\to2$ and $k^2N/(\log k)^2\to4$. The last term tends to zero by $\log k=o(k^{1/4})$. See [LogScale](../../../lean/lean-4.34.1/Response/Regular/LogScale.lean) and [SizeLimit](../../../lean/lean-4.34.1/Response/Regular/SizeLimit.lean). With $b=16R/v$, $bd\log k\to9216$. Hence $b(d/2)520U\to0$ and $260bdB\to14\,376\,960$. [AbsorptionLimit](../../../lean/lean-4.34.1/Response/Regular/AbsorptionLimit.lean) proves these limits, so the finite certificate applies with the stated constants.

This proves the first inequality of Warning II (3) in the finite word model, uniformly over all feasible couplings. The derivative and pinned conditional normalizer estimates required later in Warning II remain separate.
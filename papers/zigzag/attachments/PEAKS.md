# Counting intersections at a peak

Here is a bound sufficient for the endpoint argument in [VIII §6](LOWER-COMPARISON.md). It avoids locating the largest term in a hypergeometric sum. Let $N=\binom nb$, $B=\binom b2$, $\mu=N2^{-B}$. Assume
$$
 R=\frac{b^2 2^{b/4}}{n+1-b}\le1,\qquad bn\le2^{3b/4-1/2},\qquad 1\le b\le n .
$$
For labels $S,T$ of size $b$ write $K(S,T)=2^{\binom{|S\cap T|}2}-1$. Then
$$
 \frac{1}{N^2}\sum_{S,T}K(S,T)\ \le\ (b+1)(1/\mu+R^2).                \tag{1}
$$

Fix $S$. Among the $N$ choices for $T$, those meeting $S$ in exactly $j$ points number at most
$$
 \binom bj\binom{n-b}{b-j}.
$$
At $j=0,1$ the cost is zero. For $2\le j\le b/2$ this cardinality divided by $N$ is at most $(b^2/(n+1-b))^j$, by allowing the last $b-j$ points to be anywhere outside the specified $j$ points. Multiplying by $2^{\binom j2}\le(2^{b/4})^j$ costs at most $R^2$ in total at that $j$.

For $j\ge b/2$ there are at most $(bn)^{b-j}$ choices. Since
$$
 B-\binom j2=\frac{(b-j)(b+j-1)}2\ge(b-j)(3b/4-1/2),
$$
the unnormalized cost at this $j$ is at most $2^B$. This includes the diagonal $T=S$. Sum over $j$ and average over $S$. See [Slice](../../../lean/lean-4.34.1/Response/Zigzag/Slice.lean), [Geom](../../../lean/lean-4.34.1/Response/Zigzag/Geom.lean) and [Cross](../../../lean/lean-4.34.1/Response/Zigzag/Cross.lean).

## Endpoints and drift

On sequences with $\phi\to0$ take $b=a-1$ and with $\phi\to1$ take $b=a$. In both cases $b/\log n\to2/\log2$ and $\mu=n^{1+o(1)}$. For the first case use the exact ratio
$$
 \mu_{a-1}=\mu_a\,a2^{a-1}/(n+1-a).
$$
[Shift](../../../lean/lean-4.34.1/Response/Zigzag/Shift.lean) checks both choices with the original floor. Now $R=n^{-1/2+o(1)}$, while the two sides of the second size condition have orders $n^{1+o(1)}$ and $n^{3/2+o(1)}$. In particular the right side of (1) is $n^{-1+o(1)}$, as proved in [Bill](../../../lean/lean-4.34.1/Response/Zigzag/Bill.lean).

For the [matching interval inequality](../README.md), let $A$ be a set of graphs on which every positive-weight matching has at least $m$ unused, unseen disjoint candidates, each of which can be inserted with weight ratio at least $r\in(0,1]$. Write $d=mr/(2N)$. For a log matching sum $F$ and a deterministic interval $I$ of length $t$,
$$
 \Pr(G\in A,\ F(G)\in I)^2
 \le ((t+1)/d)^2(b+1)(1/\mu+R^2).
$$
If $d=n^{o(1)}$ and $t=n^{\gamma+o(1)}$ for any fixed $\gamma<1/2$, this vanishes uniformly in the location. See [Limit](../../../lean/lean-4.34.1/Response/Zigzag/Limit.lean). The hypotheses about available insertions and their prices refer to the actual matchings. The final passage to the chromatic number also needs the comparison with the root.

## How much ground can a matching cover?

On these same sequences, fix $\delta>0$ and put $s=\lfloor\delta n/b\rfloor$. Marking a member of a matching of size $j+1$ and deleting it maps injectively into matchings of size $j$ together with a new $b$-set on the remaining $n-jb$ vertices. Each matching of size $s$ is available with probability $2^{-sB}$ because its tests use disjoint edge sets. Also
$$
 \binom{n-r}b\le\binom nb\exp(-rb/n)
$$
by comparing the factors of the falling factorials. Consequently the expected number of available matchings of size $s$ is at most
$$
 \frac{\mu^s}{s!}\exp\{-b^2s(s-1)/(2n)\}.
$$
In the log of this bound, division by $s\log n$ gives an upper limit of at most $-\delta/\log 2$. Indeed $\log s/\log n$ and $\log\mu/\log n$ both tend to one, while $b(s-1)/n\to\delta$. By Markov's inequality such a matching is absent with high probability, ruling out every larger one by taking subsets. Choosing $\delta$ slowly decreasing to zero gives a deterministic $s$ with $bs/n\to0$ such that with high probability **every** available matching has fewer than $s$ labels. The argument uses no conditioning on a chosen matching.

See the [mark-and-delete injection](../../../lean/lean-4.34.1/Response/Zigzag/Match.lean), [graph count](../../../lean/lean-4.34.1/Response/Zigzag/Mass.lean), [finite moment bound](../../../lean/lean-4.34.1/Response/Zigzag/First.lean) and [vanishing cutoff](../../../lean/lean-4.34.1/Response/Zigzag/Rare.lean).

## Unseen candidates

For the deterministic cutoff just obtained, put $Q=\binom{n-bs}b$ and $m=\lceil Q/2\rceil$. Comparing falling factorials gives
$$
 \left(\frac{n-bs-b}{n}\right)^b\le Q/N\le1 .
$$
Hence $m/N=n^{o(1)}$. The expected visible count is $N2^{-B}$, so even the weaker estimate $2^{-B}\le2^{-b}$ suffices to make $\Pr(Y\ge m)=o(1)$. Outside the two exceptional events, every visible matching leaves at least $Q$ disjoint candidates and strictly fewer than $m$ of these can already be visible. This verifies the availability condition simultaneously for every matching.

[Windows](../../../lean/lean-4.34.1/Response/Zigzag/Ball.lean) now has only deterministic hypotheses on the weights. For any sequence of nonnegative packing weights with positive empty term and with new disjoint insertions costing at most $n^{o(1)}$ multiplicatively at sublinear vertex coverage, every interval of length $n^{\gamma+o(1)}$ for $\gamma<1/2$ has vanishing probability under the original uniform graph log sum. No typical-graph hypothesis remains in this statement.

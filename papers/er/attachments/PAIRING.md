# Counting nearly legal pairings by two endpoint weights

Fix a word $w$ on $2m$ labelled sockets with empirical distribution $p$ on a finite alphabet $A$. Permute the word uniformly into the two ends of $m$ indexed edges. Let $K$ be a nonnegative symmetric kernel. Choose finite real prices $u_a$ satisfying $\sum_b p_bK(a,b)\le e^{u_a}$. Then
$$
 \mathbb E_{\rm shuffle}\prod_{ij}K(w_i,w_j)
 \le (2m+1)^{|A|}\exp\left(m\sum_a p_a u_a\right).
 \tag{1}
$$

In the independent experiment each socket has law $p$. Multiply $K(a,b)$ by $\exp(-(u_a+u_b)/2)$. Its new expectation on a single edge is at most
$$
 \sum_{a,b}p_a p_b K(a,b)\frac{e^{-u_a}+e^{-u_b}}{2}
 = \sum_a p_a e^{-u_a}\sum_b p_b K(a,b)\le1.
$$
Independence gives the same bound on the product. Conditioning on the original histogram costs at most $(2m+1)^{|A|}$ by the [mode estimate](TYPES.md). The conditional word is uniform on the permutation orbit. On this orbit the factor we inserted has constant product $\exp(-m\sum p_a u_a)$, giving (1). Zero frequencies are allowed.

For any symmetric error function $B$, put $K(a,b)=\exp(-tB(a,b))$, $t\ge0$. On the event $\sum B\le r$, the product is at least $e^{-tr}$. Thus (1) multiplied by $e^{tr}$ bounds the probability of that event. This argument counts repeated errors with multiplicity.

## Application to two colourings

Label each socket by its two extension colours. Set $B=1$ if the edge is monochromatic in at least one colouring and zero otherwise. If each extension has at most $r_0$ conflicts we can use $r=2r_0$. Let $p$ now denote the joint distribution of colours at a socket. At $(i,j)$ the mass of legal partners is
$$
 L_p(i,j)=1-\sum_b p_{ib}-\sum_a p_{aj}+p_{ij}.
$$
Take $u_{ij}=\log(L_p(i,j)+e^{-t})$. These prices are valid even before the colour margins have converged.

Suppose $2m/n\to d$, $r=o(n)$ and $p\to X/k$ with $X$ doubly stochastic, $k>2$. First hold $t$ fixed and let $n$ tend to infinity, then let $t$ tend to infinity. The limiting legal masses $(k-2+X_{ij})/k$ are strictly positive. The log probability per vertex has upper limit at most
$$
 \frac d2\sum_{ij}\frac{X_{ij}}k\log\frac{k-2+X_{ij}}k
 =d\log\frac{k-1}k+
 \frac1k\sum_i\frac d2\sum_j X_{ij}\log\frac{k(k-2+X_{ij})}{(k-1)^2}.
$$
Subtracting the contribution of two independent single-colouring exponents leaves the bonus term in [the mixed estimate](../../shared/overlap.md). This proves the pairing part of [ER III (12)](ER-PRUNING.md) without counting symmetric endpoint tables.

The Lean lemmas are [condition and two_ends](../../../lean/lean-4.34.1/Response/ER/ShuffleBound.lean), [symmetric_bound and budget_bound](../../../lean/lean-4.34.1/Response/ER/Symmetric.lean) and [clash_bound](../../../lean/lean-4.34.1/Response/ER/Clash.lean).

## Adding the assignment count

For each degree class $i$ let $n_i$ be its size and $q_i$ the joint colour law within it. Give the vertices independent colours with these joint laws. Every assignment with exactly these histograms has probability $\exp(-\sum_i n_i H(q_i))$. This gives an upper bound on their number by inversion, even when a class is empty. The socket histogram of each assignment is prescribed. Thus its expected contribution can be bounded by (1), with the same prices for all the assignments. The resulting [finite expected count](../../../lean/lean-4.34.1/Response/ER/ExtensionPairs.lean) holds for any subset of the assignments.

For a sequence of profiles converging to the Poisson law, write $q_i=Y^i/k$ for the limiting vertex laws at each degree. When the socket and vertex laws are related by size bias, [mixed_rate](../../../lean/lean-4.34.1/Response/ER/MixedRate.lean) bounds
$$
 \sum_i f_i H(q_i)+\frac d2\sum_a p_a\log L_p(a)
 \le 2s_*-0.4/k
$$
under the explicit window and mixed-overlap assumptions of [the row calculation](../../shared/overlap.md). The [pairing term](../../../lean/lean-4.34.1/Response/ER/PairCost.lean) uses both margin equalities. Only the first-coordinate balance at each degree is needed in the vertex term.

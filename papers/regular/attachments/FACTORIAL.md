# From mixed factorial moments to joint point probabilities

We give a direct argument that also applies to weighted counts. It fills in the passage from mixed cycle moments in [Marked Pairings, §5](MARKED-PAIRINGS.md) to the point-mass inputs of [small-subgraph conditioning](CONDITIONING.md).

Let $X=(X_i)_{i\in I}$ be a vector of nonnegative integer counts, with $I$ finite. Let $w$ be any sequence of nonnegative weights on finite sample spaces. Write $\mathbb E_w$ for the sum with these weights, without requiring exact normalization at each size. Suppose that for every subset $T\subseteq I$ and nonnegative integers $k_i$,
$$
 \mathbb E_w\prod_{i\in T}\binom{X_i}{k_i}
 \longrightarrow \prod_{i\in T} \frac{r_i^{k_i}}{k_i!}.
$$
These are mixed falling factorial moments divided by the factorials of the orders. The empty subset asserts convergence of total mass to one. Then the weighted point masses converge to those of independent Poisson variables of means $r_i$.

For one integer $n$ and a target $j$ put
$$
 B_b(n)=\sum_{k=0}^b(-1)^k\binom{k+j}{j}\binom{n}{k+j}.
$$
If $n>j$ this equals $\binom nj(-1)^b\binom{n-j-1}b$ by the alternating binomial identity. The cases $n<j$ and $n=j$ give zero and one respectively. Hence $B_{2m+1}\le{\bf1}_{n=j}\le B_{2m}$. If the moments converge to $c r^k/k!$, take the limit for each fixed truncation and then let $m$ grow. Both bounds give $c e^{-r}r^j/j!$.

For disjoint index sets $S,T$ apply induction on $|S|$ to products of the point events on $S$ and the binomial coefficients on $T$. To add index $i\notin S\cup T$ to $S$, absorb the other factors into the nonnegative weight. All its moments in the $i$ coordinate are known by the induction hypothesis with $T$ replaced by $T\cup\{i\}$. The one-coordinate assertion therefore applies, with $c$ the limiting product on the old sets. Taking $S=I$ completes the proof. This avoids any interchange between an infinite signed series and a limit of empirical distributions.

[Sieve](../../../lean/lean-4.34.1/Response/Regular/Sieve.lean) proves the two finite bounds and the scalar limit. [Factorial](../../../lean/lean-4.34.1/Response/Regular/Factorial.lean) gives the multivariate argument and the resulting theorem on regular graph space. The latter still needs the mixed moments under the uniform and weighted graph laws and a second-moment upper bound for the weight.
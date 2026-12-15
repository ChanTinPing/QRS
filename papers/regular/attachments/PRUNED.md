# Near pairs and the restricted second moment

[pruned_second](../../../lean/lean-4.34.1/Response/Regular/PrunedSecond.lean) combines the finite middle and near estimates for Warning I. The probability space is a uniform permutation of a labelled tape of $dN$ sockets before pairing opposite ends. For each outcome let $Z$ count retained warnings, with the retained family and centre map allowed to depend on the outcome. Let $L$ count ordered retained pairs for which every hard-hard cell has size at most $5\delta N/k$.

For each fixed $0<\delta\le .001$ with $100e^2\delta\le .05$, for all sufficiently large $k$, all degrees in the [middle band](ORDINARY.md) and each $\varepsilon>0$, there are a balance parameter and $\rho>0$ such that for all sufficiently large $N$
$$
  \mathbb E Z^2 \le \mathbb E L + e^{\varepsilon N}\mathbb E Z + e^{-.02 N/k}.
$$
The hypothesis is [Pruned](../../../lean/lean-4.34.1/Response/Regular/Pruned.lean) on each realization. Empty families are permitted. Nonempty families satisfy the [middle restrictions](WARNING-MIDDLE.md), with the following additional bounds.

* Each hard colour occurs at most $(1+\delta)N/k$ times. Total hard counts vary by at most $a$.
* For each retained warning, a set of hard sites with at most $6\delta N/k$ per colour in which every site receives all its support for some alternative colour from inside the set has size at most $r$.
* $2r+a\le \rho N$ and $K=|B|+\lfloor dN/g\rfloor\le \rho N$, where $B$ hits every nonempty supported set of sockets of size at most the short-set cutoff $g$ as specified by the network predicate.

## Counting argument

Pairs omitted by the low and middle tests have a cell exceeding $(1-5\delta)N/k$ in every hard row. These cells lie in distinct columns by the column cap. Denote the induced permutation by $\pi$. In the first warning take all hard sites whose second centre differs from the relabelled first centre. There are at most $6\delta N/k$ such sites per colour.

At each such site of first colour $i$, the second available list contains a colour $c\ne\pi(i)$. A first incoming signal of colour $\pi^{-1}(c)$ must originate at a first hard site of that colour. The second centre at its origin cannot be $c$ by validity and availability at the receiving site. This gives [internal support](../../../lean/lean-4.34.1/Response/Regular/LostSupport.lean), so the changed hard set has size at most $r$. At most $r+a$ more sites can become hard. Thus at most $2r+a$ centre entries differ.

For each first warning, sum over permutations and exact error sets. The [network fibre bound](../../er/attachments/BITS.md) charges at most $2^K$ messages per centre assignment. For $0<t\le 1$, each error set has weight at least $t^{2r+a}$, so the number of near pairs is at most
$$
 Z\,k!\,2^K(1+t(k+1))^N t^{-(2r+a)} .
$$
Choosing $t$ small for fixed $k,\varepsilon$, then $\rho$ small and finally $N$ large gives the near term. The [middle estimate](WARNING-MIDDLE.md) applies after averaging. The three classes need only cover all ordered pairs.

This argument controls the complementary regions without assuming pair multiplicities. It does not show that planting retains most first-moment mass. The [star-law inequality](LOW-OVERLAP.md) applies at limiting margins in the low region for $5\delta\le\eta$. The empirical type calculation, local fluctuations and cycle conditioning are separate steps.
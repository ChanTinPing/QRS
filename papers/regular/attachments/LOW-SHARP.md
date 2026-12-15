# Summing the entire low region

Fix a scalar solution with the positivity assumptions of `FixedInput`, $k\ge3$ and $d=n+1$ with $n\ge2k$. Write $R=\log Z_d-(d/2)\log q$, let $P$ be the planted star law and let $P_2=P\otimes P$. Write $J$ for the ordered two-copy port law and $B$ for any [integral chart](PIVOT.md) of the pair model. Define

$$
M_2(B)=c(P_2,J)\int_{\mathbb R^r}
    \exp\big(\mathcal Q(B_{\rm tan}x)\big)\,dx
$$

using the [pointwise normalisation](GAUSSIAN-POINT.md) and the [mesh](MESH.md). The following result uses strict negativity of $\mathcal Q$ on nonzero free vectors and `LowOverlap` at cap $5\delta$. This latter hypothesis is proved for the relevant parameters in [Warning II](LOW-OVERLAP.md).

For every $A>M_2(B)$ there exists $t_0>0$ such that for every sufficiently large admissible $N$, simultaneously for $0<t\le t_0$,

$$
 e^{-2NR}\,\mathbb E\#\{(u,v)\in U^2:\ \forall i,j,\ 
   k\,\#\{w:h_u(w)=i,\ h_v(w)=j\}/N\le 5\delta\}\le A.
$$

Here the expectation is for a uniform permutation of the grouped sockets. The family $U$ can depend arbitrarily on the pairing. Each member must be a valid message with empirical star frequencies between $e^{-t}P$ and $e^tP$ entrywise. In particular two members can have different empirical types. The statement includes the union of all permitted types without paying their number. The Lean entry is [Low.sharp_low](../../../lean/lean-4.34.1/Response/Regular/LowFull.lean).

## Proof

1. Given the two messages and their grouping, read off the joint incoming tape. Its outgoing tape recovers the ordered pair. Port reversal holds exactly. The marginal frequencies obey the two prescribed bounds. The hard-cell cap holds with the weaker denominator $k-1$. Thus the expectation is bounded by the matching sum on all such joint tapes. [Low.broad_average](../../../lean/lean-4.34.1/Response/Regular/LowBroad.lean) works before any division by the exponential scale.

2. Fix $\epsilon>0$. For a joint law $\nu$ let $J_\nu$ be its induced port law. On the exact marginal slice, the inequality
$$
 H(\nu)-\tfrac d2 H(J_\nu)\ge 2R
$$
rewrites as the information inequality in Warning II, by cancellation of the one-letter prices between the star and the reversible ports. Hence $\nu=P_2$. By compactness, for some $b>0$, whenever $0<t\le b$, every allowed law outside the closed $\epsilon$-window around $P_2$ in coordinate sup norm has rate at most $2R-b$. Otherwise a sequence with tolerances and gaps tending to zero has an exact subsequential limit of rate at least $2R$, while some coordinate remains at distance at least $\epsilon$. The argument uses continuity of $x\log x$ at zero. See [Low.isolated](../../../lean/lean-4.34.1/Response/Regular/LowIsolation.lean).

3. Apply the type bound with polynomial payment only to the exterior. It contributes at most $\exp(-Nb/2)$ after normalization, hence at most $\epsilon$ eventually. On the interior enlarge to *all* reversible joint types in the window and use the exact factorial sum. See [Low.central_bound](../../../lean/lean-4.34.1/Response/Regular/LowCentre.lean) and [Low.tail](../../../lean/lean-4.34.1/Response/Regular/LowTail.lean).

4. Write $F(N,m,\epsilon)$ for the exponential-normalized central sum at $2m=Nd$. There exists a **fixed** $\epsilon>0$ for which $F(N,m,\epsilon)+\epsilon\le A$ eventually. Indeed, if this failed, for each $j$ choose a violating $N_j\ge2(j+1)^4$ at radius $1/(j+1)$. Now the radii vanish while their products with $\sqrt{N_j}$ diverge. The central sum along these choices converges to $M_2(B)$, a contradiction. This argument avoids any uniform-in-radius version of the Gaussian approximation. See [Low.diagonal](../../../lean/lean-4.34.1/Response/Regular/LowDiagonal.lean) and [Low.sharp](../../../lean/lean-4.34.1/Response/Regular/LowSharp.lean).

The strict quadratic stability and evaluation of $M_2(B)$ remain separate tasks. This upper bound alone does not establish a cycle-conditioned second moment.

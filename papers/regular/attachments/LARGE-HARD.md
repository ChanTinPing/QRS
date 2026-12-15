# Large-error hard centres satisfy the local inequality

[uniform_hard_large](../../../lean/lean-4.34.1/Response/Regular/UniformHardLarge.lean) proves that for every fixed window constant, every tilt $0<t\le1/2$ and cutoff $\eta\le10^{-13}$, for all sufficiently large $k$, every degree and fixed point in the window and every admissible coupling with the hard centre cutoff, **every supported hard-hard centre with $k e_a\ge10^{-20}$ satisfies**
$$
 \log G_a(1)-G_a'(0)\le d t e_a/48.
$$
Here $d$ is the actual number of slots. This is the first term of (Q) alone. No smallness of the global divergence is needed.

## Absorption of the logarithmic estimate

In the window $1.999 k\log k\le d\le3k\log k$. The slot discount obeys $M\le(49+15360/t)\log^{11} k$ eventually. [PolylogRate](../../../lean/lean-4.34.1/Response/Regular/PolylogRate.lean) and [DiscountRate](../../../lean/lean-4.34.1/Response/Regular/DiscountRate.lean) show in particular that
$$
 \log(1+2Me)\le t\log k/10^8 .
$$
Thus $k(1+2Me)^2\exp(-0.9d/k)\le1$. In [PenaltySmall](../../../lean/lean-4.34.1/Response/Regular/PenaltySmall.lean), $\log k\ge(\log 1024+2)10^{23}/t$ suffices to absorb the constant and one extra unit under the lower bound on $k e_a$. Together these inequalities make the [endpoint bound](DEFICIT.md) plus one at most $dt e_a/48$.

## The derivative costs at most one

Every cell of the empirical and reference port marginals has mass at most $2/k$. Thus $k\sum_x(r_x-\mu_x)^2\le4$. Together with $e_a\le3$ this gives $V_a\le3$ and $W_a\le12$ by [BoundedSizes](../../../lean/lean-4.34.1/Response/Regular/BoundedSizes.lean). In the verified [first-order bound](FIRST-ORDER.md), take $A=20000000$. Eventually $A\log^6(k)/\sqrt{k}\le1/30$ and $A/\log^4(k)\le1/6$. [UnitDerivative](../../../lean/lean-4.34.1/Response/Regular/UnitDerivative.lean) therefore gives $|G'_a(0)|\le1$, as needed.

The small-error hard rows use [HARD-INPUT](HARD-INPUT.md) and [HARD-ENERGY](HARD-ENERGY.md). The scalar substitutions in that estimate and the wildcard case remain separate steps.
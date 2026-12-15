# Summing the pinned errors

We give the finite summation used in [Warning II, §6](WARNING-LOW.md). Let $r,\mu$ here denote the two centre laws, $J_a=G'_a(0)$, $s_a$ the soft indicator and $z=m^{-1/2}$. The conditional derivative has mean zero under $\mu$. Therefore for any $t>0$
$$
 \sum rJ=\sum(r-\mu)J
 \le t D(r\|\mu)+\frac1{2t}\sum(r+\mu)J^2 .
$$
Indeed $(r_a-\mu_a)^2\le2(r_a+\mu_a)\operatorname{cost}(r_a,\mu_a)$, where the scalar cost is $x\log(x/y)-x+y$. Apply Young's inequality in each cell.

Suppose that the right side of (16), with constant $C$ including $m^\xi$, bounds $\log G_a(1)-J_a$ up to an extra charge $E_a$. This is valid with zero charge on regular rows by $\log G\le G-1$ and with the irregular-row bounds elsewhere. The mixed term satisfies
$$
 z^2 B_a A_a\le\tfrac12(z B_a^2+z^3 A_a^2).
$$
Since $0\le z\le1$, [star_sum](../../../lean/lean-4.34.1/Response/Regular/StarSum.lean) gives
$$
 \sum r\log G(1)\le tD(r\|\mu)+\frac1{2t}\sum(r+\mu)J^2
 +\sum rE+C\left(\sum rsB^2+\tfrac32z\sum rB^2+
             \tfrac32z^3\sum rA^2\right).
$$
Choosing a small fixed $t$ suffices for strict negativity after absorption. Letting $t$ decrease at rate $(\log m)/\sqrt m$ recovers the vanishing derivative coefficient in the manuscript.

For (11) with one replaced coordinate use a source law $\sigma$ and note that $\sum_i\sigma_{ij}\le Q\mu_{*,j}$ implies
$$
 \sum_{ij}\sigma_{ij} B_{*,j}^2\le Q\sum_{ij}\mu_{ij}B_{ij}^2.
$$
The same argument with $\sum\sigma\le Q'\mu_{*,*}$ works for two replaced coordinates. The required factors are $Q=O(m)$ and $Q'=O(m^2)$ by the marginal caps and planted cell lower bounds. In each of $A$ and the derivative bound, the square of the sum of four contributions is at most four times the sum of squares. [Preimage](../../../lean/lean-4.34.1/Response/Regular/Preimage.lean) proves these three comparisons. With (10), the estimates for $\sum rA^2$ and $\sum(r+\mu)J^2$ then have factors $O(m)$ and $O((\log m)^2/m)$ respectively relative to $D_0+E$ in the notation of Warning II. These comparisons leave the local pinned estimates and irregular charges as mathematical inputs.
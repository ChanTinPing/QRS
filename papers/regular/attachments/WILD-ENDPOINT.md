# Two weights for the exceptional endpoint

The [remaining rows](SCALES.md) have at least one wildcard. We keep the existing expansion over *all* sets with at least two absences per wildcard coordinate. This avoids changing the inclusion–exclusion coefficients to use exactly two designated absences. Write $d$ for the number of slots and $A=2Me$ for the placement factor.

## Input hypotheses

Let $p$ be the endpoint letter law at a fixed source, with marginals $p_1,p_2$. For each coordinate $l$ suppose there are nonnegative losses $r_l(i)$ with
$$
 \sum_i r_l(i)\le (1/2+10^{-16})/k,\qquad
 p_l(i)\ge (1-10^{-16})/k-r_l(i)
$$
on the required letters. Assume $p(i,j)\le h=10^{-18}/k$ on pairs of required letters. These are **WildInputs** in [UniformWildLog](../../../lean/lean-4.34.1/Response/Regular/UniformWildLog.lean).

## Summation

For designated sets $I,J$ put $n=|I|+|J|$, and let $U$ be the probability of avoiding both. The endpoint estimate charges
$$
  512 k^s \sum_{I,J} A^n \exp[-d(1-U)]
$$
where $s$ is twice the number of wildcard coordinates and $s\le n$. Multiply the sum by $z^s$ for $z=k^{1-10^{-13}}$.

* When $n\le128$, use $|I||J|\le32n$ to charge the intersections to individual letters. Each selected letter contributes at most $zA\exp[-d(p_l(i)-32h)]$. Since $1+A\le k^{10^{-15}}$ and $d\ge(2-10^{-15})k\log k$ eventually, this is at most one everywhere and at most $1/k$ unless $r_l(i)>10^{-16}/k$. There are at most $10^{16}$ exceptions per side. The weighted powerset sum is therefore at most $\exp(1+10^{16})$ on each side.
* When $n>128$, take $y=k^{1/8}$. Since $z^s\le y^{64}$, use $y^{-64}(yA)^n$ in place of $z^s A^n$. Discard at most 16 letters per coordinate with loss above $1/(16k)$. All retained marginals are at least $.9/k$. The [defective avoidance bound](../../../lean/lean-4.34.1/Response/Regular/DefectiveAvoidance.lean) gives
$$
 y^{-64}(1+yA)^{32}\,2\exp\!\big[k(1+yA)^2\exp(-.9d/k)\big]\le 2e,
$$
using $1+yA\le y^2$ and $k y^4\exp(-.9d/k)\le1$.

Both weighted contributions stay bounded independently of $k$. After division by $z^s$ the logarithmic loss from the outside factor is at most $4\cdot10^{-13}\log k$ plus a constant. The supported endpoint is positive and the first derivative is bounded by one. Consequently **uniform_wild_log** gives
$$
 \log G_a(1)-G_a'(0)\le 10^{-12}\log k.
$$
The proof is uniform in the degree window for each fixed tilt in $(0,1/2]$. It still requires the two marginal inequalities and joint cap for the actual wildcard law, and a sufficient entropy charge on any irregular row.
# Uniform contraction for directional tests

The perturbation estimate in [Warning II, §3.1](WARNING-LOW.md) admits a bound independent of the tilt strength. At one entry let $x,y$ be the actual and reference masses. Write $u,v$ for the two [directional masses](DIRECTIONAL.md). Their product and sum satisfy $uv\ge xy$, $u+v\le x+y$, and both masses are nonnegative. Consequently
$$
 (u-x)(u-y)\le0,\qquad
 (\sqrt u-\sqrt y)^2\le(\sqrt x-\sqrt y)^2.
$$
Thus there is no need to differentiate any of the four cases of the gauge or assume positive cell masses.

For vectors use $H^2(x,y)=\sum_i(\sqrt{x_i}-\sqrt{y_i})^2$. Cauchy gives
$(\sqrt{\sum x}-\sqrt{\sum y})^2\le H^2(x,y)$.
The same proof on each fibre of an arbitrary map gives contraction under grouping. Let $\widehat u,\widehat y$ be the vectors divided by their positive total masses. The elementary bound
$$
 \Big(\sum y\Big) H^2(\widehat u,\widehat y)
 \le 4 H^2(u,y)
$$
follows by adding and subtracting $\sqrt{u_i}$ in $\sqrt{\sum y}(\sqrt{\widehat u_i}-\sqrt{\widehat y_i})$, squaring, and using the bound on the totals. In particular no inverse mass of the tilted row occurs.

Let $g,w$ be any common grouping of $\widehat u,\widehat y$, respectively. If every grouped entry is at most $U$, then
$$
 \Big(\sum y\Big)\sum_j (g_j-w_j)^2
 \le 16 U H^2(x,y).
$$
Indeed $(\sqrt{g_j}+\sqrt{w_j})^2\le4U$. Apply this once with the identity map and once with each coordinate projection. In (9) take $y=W_a$, $U=C/m$, and $x=h_a$ on ordinary rows. On other rows take $x=y$, so the gauge returns $y$ and the distance vanishes. This treats the change due to the gauge. The separate comparison of normalized $W_a$ with $P_a^0$ uses the marginal cancellations in §3.1. See [Hellinger](../../../lean/lean-4.34.1/Response/Regular/Hellinger.lean) and [Perturbation](../../../lean/lean-4.34.1/Response/Regular/Perturbation.lean).

## Removing a factor of the alphabet size

Let $A=q/(1-p)^2$ and let $J$ be the single-letter matrix in [Warning II, §2](WARNING-LOW.md). Write $S=\sum_{ij}\delta_{ij}^2$. For a signed vector $f$ of sum zero the two possibilities for a row of $J$ give
$$
 (Jf)_*=-A(1-p)p f_*,\qquad
 (Jf)_v=-A(pf_*+f_v).
$$
In particular $|(Jf)_a|^2\le4A^2\sum_i f_i^2$. For a fixed conditioning pair $(a,b)$ the difference $W-P^0$ is the array $J_{ai}J_{bj}\delta_{ij}$. Its squared norm is at most $A^4 S$ by the entrywise cap. For its first marginal, apply the signed-vector estimate to each row of $\delta$ and use $J_{ai}\le A$ to obtain a squared norm of at most $4A^4 S$. Transposition gives the other marginal.

For $Z=\sum W$, the elementary Cauchy estimate would introduce a factor of $k+1$ in the bound for $(Z-1)^2$. Instead take $f_i=\sum_j J_{bj}\delta_{ij}$. The vanishing column sums of $\delta$ imply $\sum f=0$. Thus the signed-vector estimate applies **twice**, giving
$$
 (Z-1)^2=|(Jf)_a|^2\le 4A^2\sum_i f_i^2\le16 A^4 S .
$$
All four estimates are in [Marginal](../../../lean/lean-4.34.1/Response/Regular/Marginal.lean).

For any of the three groupings write $P$ for the grouped product base, $Y$ for grouped $W$, $w=Y/Z$, and suppose each entry of $P,g,w$ is bounded by $U$. If $\sum(Y-P)^2\le D$ and $(Z-1)^2\le R$, then
$$
 Z^2\sum(g-P)^2\le3(16UZ H^2(x,y)+D+RU).
$$
Indeed $Z(g-P)=Z(g-w)+(Y-P)-(Z-1)P$ and $\sum P^2\le U$. This is [product_perturbation](../../../lean/lean-4.34.1/Response/Regular/ProductBase.lean). Summing the three instances and multiplying by $m$ gives
$$
 Z^2 B_a^2\le 3m\left(48 UZ \bar e_a+(9+48U)A^4 S\right).
$$
Under the caps and mass bounds of §3.1, $U=O_\lambda(1/m)$, $A=O(1)$ and $Z=1+O(1/m)$. Substitution of (3) gives the first estimate in (9). The second follows directly from $\sum(g-P)^2\le\sum g^2+\sum P^2\le2U$ in each grouping. The finite results take the nonnegativity, caps and mass hypotheses explicitly. The asymptotic checks of those hypotheses for the exceptional-row construction remain separate.
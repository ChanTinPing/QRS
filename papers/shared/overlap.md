# From row estimates to a gap for mixed overlaps

The same finite argument works in [the regular graph](../regular/attachments/WARNING-REDUCTION.md) and [the independent-edge model](../er/attachments/ER-PRUNING.md). It needs only one orientation of the entropy estimate. The point is to charge each row for mass outside the columns used by large entries. The column sums then cancel the total charge.

Let $X$ be a doubly stochastic $k$ by $k$ matrix, $k\ge1000$, and $r_i$ the upper estimate on the excess rate for row $i$ before averaging. Write $m=k-1$. For a row $x$, put $x(T)=\sum_{j\in T}x_j$. We use the following individual estimates from the two papers, with a fixed $c>0$.

* For a small row all entries are at most $10^{-3}$ and $r\le-.44k\sum_j(1/k-x_j)_+^2$.
* A large row has a distinguished entry $x_j=1-u>1/2$. With $w$ the remaining entries divided by $u$, assume
$$
 r\le .52/m-cu D(w\|U_m)-.95u\,\mathbf1_{\{mu>16\}} .
$$
  At $u=0$ take the entropy term to be zero. Choose the cutoff for large rows small enough that $100ce^{2/c}u\le .05$.
* Intermediate maxima stay in a fixed compact subinterval of $(0,1)$, so the estimate $r\le-1$ suffices once $k$ is large. One such row already gives $\sum_i r_i\le-.4$, since the remaining rows earn at most $.6/k$ each.

The cutoffs can be made stricter to meet a given mixed-overlap condition. If some entry is at least a fixed $\eta>0$, require every small entry to be less than $\eta$. If some row has maximum bounded away from one, choose the large-row cutoff closer to one. Therefore in the absence of intermediate rows both classes occur.

## Two prices for crossing the cut

The distinguished columns $C$ of the large rows $A$ are distinct by the column sums. Put $h=|A|=|C|$, $\ell=k-h$, $T=C^c$. In particular
$$
 \sum_{i\in A}X_i(T)=\sum_{i\notin A}X_i(C).
$$
Both sums equal $h$ minus the mass of the rectangle $A\times C$. Write $R_i=kr_i$.

If $\ell\ge100$, the inequality $(1/k-z)_+^2\ge k^{-2}-2z/k$ gives
$$
 R_i\le -.44h+.88kX_i(C)\quad(i\notin A).
$$
For a large row, $X_i(T)\le u$. When $mu\le16$ charge at most $.88\cdot16$ in the numerator over $m$ and otherwise use the negative term in the line estimate. This gives
$$
 R_i\le16-.88kX_i(T)\quad(i\in A).
$$
Summing cancels the mass terms and yields $\sum_i R_i\le16h-.44h\ell\le-.4k$. The last inequality follows from $(h-1)(\ell-100)\ge0$ and $k\ge1000$.

If $\ell\le100$, every small row has $X_i(T)\le.1$, hence $R_i\le -1.8k+2kX_i(C)$. For a large row test its residual divergence at height $2/c$ on $T$. For $y=u/m>0$ the scalar inequality
$$
 z\log(z/y)-z+y\ \ge\ tz-y(e^t-1)
$$
follows from the logarithm bound at $ye^t/z$, with the zero case by continuity. Sum over all nondistinguished entries, taking $t=0$ off $T$. This gives
$$
 cuD(w\|U_m)\ge 2X_i(T)-.05/m
$$
by the cutoff on $u$. Thus $R_i\le.6-2kX_i(T)$. Again the mass terms cancel, giving $\sum_i R_i\le.6h-1.8k\ell\le-.4k$.

In either case the average excess rate is at most $-.4/k$. The proof uses a fixed test height and has no limiting argument on the number of exceptional columns.

## Lean

[Across](../../lean/lean-4.34.1/Response/Overlap/Across.lean) proves the exact cancellation. [Charge](../../lean/lean-4.34.1/Response/Overlap/Charge.lean) and [Mixed](../../lean/lean-4.34.1/Response/Overlap/Mixed.lean) give the matrix inequality. [Flat](../../lean/lean-4.34.1/Response/Overlap/Flat.lean), [Debt](../../lean/lean-4.34.1/Response/Overlap/Debt.lean) and [Peak](../../lean/lean-4.34.1/Response/Overlap/Peak.lean) derive its inputs from the individual row estimates. The next section derives these estimates for the ordinary row functional.

## A finite bound starting directly from the colour probabilities

Take $m=k-1$, $L=\log m$ and $s_*=\log k+(d/2)\log(m/k)$. Assume
$$
 k\ge1000,\quad L\ge128,\quad L\le d/(2m)\le1.01L,\quad ms_*\ge .495 .
$$
For a probability row $x$ put
$$
 G_0(x)=-D(x\|U_k)+\frac d2\sum_i x_i\log\!\left(\frac{k(k-2+x_i)}{m^2}\right).
$$
Choose $0<\delta\le .001$ with $100e^2\delta\le .05$ and $\delta^2\log k\ge512$. Suppose some entry is at least $\delta$ and some row has all entries at most $1-\delta$. Then
$$
                 \frac1k\sum_i G_0(X_i)\le -.4/k.
$$
In fact the same inequality holds with rowwise increments of up to $(\delta/8)D(x\|U_k)$ if the maximum is at most $1-\delta$, and $.0001u+.005/m$ if the maximum is $1-u>1-\delta$. For any fixed sufficiently small cutoff the numerical conditions hold eventually in the windows used in the two manuscripts.

**Small and intermediate maxima.** Put $D(z,y)=z\log(z/y)-z+y$ for $z\ge0$, $y>0$. The entropy test above gives
$$
 2y D(z,y)\ge (y-z)^2\quad(z\le y),\qquad
 4z D(z,y)\ge (z-y)^2\quad(z\ge y).
$$
For the first take $t=(z-y)/y$ and $e^t\le1+t+t^2/2$. For the second take $t=(z-y)/(2z)$ and $e^t\le1/(1-t)$. Consequently, with $y=1/k$ and $0\le z\le r$, we have $b(z-y)^2\le D(z,y)$ whenever $2b\le k$ and $br+1\le\log(k/(4b))$. Indeed the previous bounds cover $z\le1/(4b)$, and above that point $D(z,y)\ge brz$.

The positive term of $G_0$ is at most $P\sum_i (x_i-1/k)^2$ with $P=dk/(2m^2)$ by the tangent to $\log$ at one. For $r=.001$ use $b=12L$, giving $P\le .1b$. Even allowing $.02D(x\|U_k)$, at least $.88$ of the divergence remains available to pay the deficit estimate above. For $r=1-\delta$ use $b=(1+\delta/2)\log k$. Since $s_*\ge0$, $d/2\le k\log k$. Hence $P\le(1-\delta/4)b$. The scalar cutoff inequality follows by $4b\le\exp(\delta\log k/4)$ using the quadratic exponential bound. If $x_j\ge\delta$, testing just that coordinate at $\log k$ gives divergence at least $\delta\log k-1$. After paying the allowed perturbation, the remaining $\delta/8$ fraction is enough to charge one unit.

**Large maxima.** At $x_j=1-u$ use the tangent at the *other* end,
$$
 \log\frac{k(k-2+z)}{m^2}
 \le-\log(m/k)-(1-z)/m.
$$
Then $1-\sum_i x_i^2\ge2u(1-u)$, and separating the large coordinate leaves the **entire** remainder divergence. We obtain
$$
 G_0(x)\le -s_* - uD(w\|U_m)
       +u[1-\log(mu)+2uL].
$$
This works since the large-row cutoff is small. For $mu\le16$ use $2uL\le .0001$ and $y(1-\log y)\le1$. The bracket contribution, even with the $.0001u$ increment, is at most $1.01/m$. For $mu>16$ use $\log(mu)\ge\log16$ when $4uL\le1$, and $\log(mu)\ge L/2$ otherwise. The incremented bracket is then at most $-.95$. This is the required peak estimate with $c=1$.

[FullGap](../../lean/lean-4.34.1/Response/Overlap/FullGap.lean) contains both conclusions, [WindowCost](../../lean/lean-4.34.1/Response/Overlap/WindowCost.lean) the numerical hypotheses, and [CostCases](../../lean/lean-4.34.1/Response/Overlap/CostCases.lean) the exact perturbation allowance. The ER correction is derived below. Both applications need the appropriate counting argument leading to the row functional.

## Degree averaging without a singular test

Let $J\sim\mathrm{Pois}(d)$ and let $y^{(j)}$ be probability rows with socket average $x=E[(J/d)y^{(J)}]$. In [ER III (12)](../er/attachments/ER-PRUNING.md) the row increment over $G_0$ is $D(x\|U_k)-E D(y^{(J)}\|U_k)$. The following argument avoids separate rules for zero cells and degree zero.

Set $T=4\log k$, $a>0$, $z_i=x_i/a$, $b_i=\max(z_i,e^{-T})$, $t_i=\log b_i$. At degree $j$ test the divergence by $\log(ka)+(j/d)t_i$. The Poisson formula then gives the upper bound $\sum_i a F(z_i)$ on the increment, where
$$
 F(z)=D(z,b)+b\{\exp[d(e^{t/d}-1)-t]-1\},\qquad
 b=\max(z,e^{-T}),\quad t=\log b .
$$
For $0\le z\le k$ and $8T^2\le d$, the expression in braces lies between zero and $4t^2/d$. Indeed $e^s\le1+s+2s^2$ for $s\le1/2$, by the quadratic estimate for negative arguments and $e^s\le1/(1-s)$ otherwise. Apply the bound twice. Thus
$$
 F(z)\le e^{-T}+(4T^2/d)(z+e^{-T}),\qquad
 F(z)\le \rho D(z,1),\quad \rho=8e^{-T}+64T^2/d .
$$
For the second bound, $z\le1/2$ gives $D(z,1)\ge1/8$. Otherwise $b=z$, and $z\log^2 z\le16T^2D(z,1)$ by the scalar inequalities above, splitting at 1 and 2.

Use $a=1/k$ for the small and intermediate cases. The increment is at most $\rho D(x\|U_k)$. For a large entry $1-u$ use $a=1$. That entry costs at most $\rho u$, since $D(1-u,1)\le u$. The first bound on the remaining entries costs at most $2k e^{-T}+4T^2 u/d$. These meet the two allowances above in the **same** numerical window. [Safety](../../lean/lean-4.34.1/Response/Overlap/Safety.lean) verifies the constants. [MixLaw](../../lean/lean-4.34.1/Response/ER/MixLaw.lean) performs the Poisson average, and [PoissonMatrix](../../lean/lean-4.34.1/Response/ER/PoissonMatrix.lean) gives the full $-.4/k$ estimate from the degree rows and their actual socket-weighted matrix.

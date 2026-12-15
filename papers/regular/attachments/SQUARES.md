# Port deviations and absolute excess on the hard block

Fix $\eta>0$ and $C$. In the [same window and fixed-point bracket](COMPARISON.md), every coupling of planted words obeys
$$
 \sum_a\delta_a^2 \le \frac{16}{k\log k}D_1,\qquad
 \left|\sum_a r_a \sum_b W_a(b)-1\right|\le 2\sum_{a\text{ hard}}\delta_a^2
$$
for all sufficiently large $k$. If the centre masses on hard labels are at most $\eta/(k-1)$, then also
$$
 \sum_{a\text{ hard}}\delta_a^2 \le \frac{16\eta}{k\log k}D_1.
$$
Here $\delta=r-\mu$. The two bounds on squared deviations have absolute constants, independent of $\eta$. None of these three inequalities requires the sign of $\mathcal F$ or symmetry of $H$. Combined with [the port comparison](COMPARISON.md) when $\mathcal F\ge0$, they give Warning II (3)–(4). The absolute excess estimate removes the entire wildcard correction term in (4).

## Proof

[WordMargins](../../../lean/lean-4.34.1/Response/Regular/WordMargins.lean) evaluates the two projections of the output law by summing over a single replica and using the one-site formula. This gives zero row and column sums of $\delta$. In particular each output mass is at most $2/k$ by the [single-letter bounds](../../../lean/lean-4.34.1/Response/Regular/CellGap.lean), and each product reference mass is at most $4/k^2$. A hard output label can only be the original centre label, since the omission mask can only erase a colour. Thus on a hard label $r_a\le r_a^0$.

For $s=1$ or $s=\eta$ take $L'=\frac12\log k$, $T=4s/(k\log k)$. For large $k$, $\log^2 k/k\le s^2$, giving $e^{L'}\mu_a\le T$. Apply [the scalar cost bound](../../../lean/lean-4.34.1/Response/Regular/Entropy.lean) with $r_a\le L'T=2s/k$, then sum over the relevant labels. In the hard case use $\eta/(k-1)\le 2\eta/k$ and nonnegative cost on all omitted labels.

It remains to control the absolute excess. Write $A=q/(1-p)^2$, $J$ for the single-letter kernel and $B(f,g)=\langle f,Jg\rangle$. Let $v_b$ be column $b$ of $\delta$, and $w=\sum_{b\text{ colour}}v_b$. By [centering](../../../lean/lean-4.34.1/Response/Regular/Kernel.lean), on the zero-sum subspace
$$
 -A\sum_{a\text{ colour}}f_a^2\le B(f,f)
 = A\left(p^2\left(\sum_{a\text{ colour}}f_a\right)^2-\sum_{a\text{ colour}}f_a^2\right)\le 0
$$
since $kp^2\le1$. After cancelling the linear terms the excess is
$$
 A\left(p^2 B(w,w)-\sum_{b\text{ colour}} B(v_b,v_b)\right).
$$
The two terms in parentheses have opposite signs after subtraction. Each has absolute value bounded by $A$ times the squared hard block, using Cauchy–Schwarz on each hard row for $w$ and again $kp^2\le1$. Thus the absolute excess is at most $A^2$ times that squared block. Finally $A^2\to1$.

See [energy_abs](../../../lean/lean-4.34.1/Response/Regular/EnergyAbs.lean), [hard_excess](../../../lean/lean-4.34.1/Response/Regular/SquareCost.lean) and [derive_squares](../../../lean/lean-4.34.1/Response/Regular/PortSquares.lean) for the finite inequalities. [uniform_squares](../../../lean/lean-4.34.1/Response/Regular/SquaresLimit.lean) supplies the simultaneous quantifiers. These estimates do not control the pinned conditional star terms required in the rest of Warning II.
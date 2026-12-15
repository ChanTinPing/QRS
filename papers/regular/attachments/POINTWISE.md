# Two local estimates suffice for the regular model

[uniform_pointwise](../../../lean/lean-4.34.1/Response/Regular/PointwiseCriterion.lean) verifies the summation and absorption steps of the [capped proof](CAPPED-CRITERION.md). It replaces the remaining weighted log estimate by two pointwise inequalities. The [uniform proof of (P)](FIRST-ORDER.md) leaves (Q) open in Lean. The argument allows a loss $k^{1/4}$ in the quadratic remainder and avoids a separate global integration proof for irregular rows.

## Exact target

Use the actual capped test, its conditional product $G_a(x)$ in Warning II §3 and $F_a=G_a'(0)$. Let $D=D_0+dE$, $z=k^{-1/2}$, $\ell=\log k$, $s_a=\mathbf1_{\{a\text{ soft}\}}$ and
$$
 V_a^2=k\sum_b(r_b-\mu_b)^2+e_a,\qquad
 B_a=V_a+V_{(*,a_2)}+V_{(a_1,*)}+zV_{(*,*)}.
$$
All sizes are nonnegative. The last three summands are used even if a coordinate is already a wildcard. This can only increase a nonnegative upper bound. A null empirical row uses zero input weights in the definition of $e_a$, as in [WEIGHTS](WEIGHTS.md).

Under the original coupling, cutoff, symmetry and feasibility hypotheses, it suffices to find a fixed constant $K\ge0$ such that
$$
 |F_a|\le K\ell^6(zV_a+z^2B_a)+K\ell^{-4}e_a \tag{P}
$$
for every centre label, and
$$
 \log G_a(1)-F_a\le
 \frac{dt}{48}e_a+\frac{kD_0}{64}s_a
 + K k^{1/4}\big[(s_a+z^2)V_a^2+z^2V_aB_a+z^4B_a^2\big]
 \tag{Q}
$$
on labels of positive centre mass. The test tilt $t$ and cutoff $\eta$ are fixed and sufficiently small as in the manuscript. The formal implication holds for every fixed $0<t\le1/2$, $0<\eta\le10^{-6}$ and $K\ge0$. The required analytic bounds are not asserted for every such choice.

The comparison with [ER VI](../../er/attachments/ER-PINS.md) uses its no-parent cases. The derivative estimate (10) gives (P), since a double substitution there has coefficient $m^{-3}$, and $\ell^6/L^{10}=O(\ell^{-4})$ for $L=\log(k-1)$. The regular-row estimate (5) has the smaller exponent $1/10$. On irregular hard rows, the logarithm after derivative subtraction is $o(de_a)$ at an unflagged vertex, which fits the first term of (Q) at fixed $t$. If the mixed threshold fails, $D_0\gtrsim_\theta L/m$, and the soft estimate ER VI (19) is at most $32\gamma L+O(\log(2+L))$. Choosing $\gamma$ sufficiently small compared with the mixed threshold absorbs this and the bounded derivative into $kD_0/64$. For the homogeneous model there are no flagged vertices, by [Warning II §4](WARNING-LOW.md).

## Verified costs

Write $w_a=r_a^0+\mu_a^0$. [UniformWordCosts](../../../lean/lean-4.34.1/Response/Regular/UniformWordCosts.lean) proves, with deliberately coarse constants, that
$$
 \sum w_a e_a^2\le18D,\quad
 \sum w_a V_a^2\le10^9 D,\quad
 \sum r_a^0 s_a V_a^2\le10^9 D/k,\quad
 \sum w_a B_a^2\le 2400\cdot10^9 k D .
$$
These bounds require no symmetry of $H$. They follow from the [port comparison](COMPARISON.md), [squared deviations](SQUARES.md) and [centre weights](WEIGHTS.md). In the last estimate, a one-coordinate replacement costs at most $256k$ by the one-letter margin bound and a double replacement at most $64k^2$ before multiplying by $z^2$. See [MaskSize](../../../lean/lean-4.34.1/Response/Regular/MaskSize.lean) and [RowCosts](../../../lean/lean-4.34.1/Response/Regular/RowCosts.lean).

The exact cancellation $\sum\mu^0_a F_a=0$ and the scalar entropy inequality give
$$
 \sum r_a^0F_a\le D_0/16+8\sum w_aF_a^2 .
$$
[DerivativePrice](../../../lean/lean-4.34.1/Response/Regular/DerivativePrice.lean) bounds the last sum before the factor eight by $10^{13}K^2(\ell^{12}/k+\ell^{-8})D$. The weighted quadratic part of (Q) is at most $4\cdot10^{12}K k^{-1/4}D$ by [SummedPrice](../../../lean/lean-4.34.1/Response/Regular/SummedPrice.lean). The combined coefficient of $D$ [tends to zero](../../../lean/lean-4.34.1/Response/Regular/PriceLimit.lean), so it is eventually at most $t/24$.

Finally the nonquadratic terms in (Q) cost at most $dtE/24+D_0/8$ since $\sum r_a^0 e_a\le2E$ and the soft mass is at most $8/k$. Together these estimates imply
$$
 \sum r_a^0 \log G_a(1)\le D_0/4+dtE/12 ,
$$
which [PointwiseSum](../../../lean/lean-4.34.1/Response/Regular/PointwiseSum.lean) uses in the verified strictness criterion. The constants in this calculation are uniform over the couplings. No error term independent of $D$ is allowed.

# Finite tests for the two-star entropy inequality

This appendix develops the estimates (6)–(8) of [Warning II](WARNING-LOW.md), separating the exact calculation on a finite alphabet from the estimates on rare rows and singleton patterns.

## Weighted masses

For an ordered pair of labels $a,b$ let $x=H_{ab}$ and $y=r_aW_a(b)=K_{ab}r_ar_b$, using the [compatibility kernel](HARD-BLOCK.md). Both are invariant under reversal. Fix $0\le t\le1/2$. Before the exceptional-row modification, define the **weighted** masses $M_{ab}$, i.e. the row quantities of Warning II multiplied by $r_a$. Let $u=\sqrt x\,\sqrt y$ and $f=1+t(x-y)/(x+y)$ with $f=1$ at the origin. Then
$$
 M_{ab}=\begin{cases}
 (1-t)u+t(x+y)/2& a,b\text{ hard},\\
 u&a,b\text{ soft},\\
 yf&a\text{ soft},\ b\text{ hard},\\
 x/f&a\text{ hard},\ b\text{ soft}.
 \end{cases}
$$
Always $M_{ab}M_{ba}\ge xy$ and $M_{ab}\ge0$. The gain is uniform:
$$
 M_{ab}+M_{ba}+\frac t3(\sqrt x-\sqrt y)^2\le x+y .
$$
For mixed labels away from the origin the deficit equals
$$
 t\frac{(x-y)^2}{x+y}\cdot\frac{1-ty/(x+y)}{f}.
$$
The first fraction is at least $(\sqrt x-\sqrt y)^2$, and the second is at least $1/3$. For like labels the coefficient in the gain is $1-t$ or $1$. Summing both orientations gives
$$
 \sum_{a,b}M_{ab}+\frac t6\sum_{a,b}(\sqrt{H_{ab}}-\sqrt{r_aW_a(b)})^2
 \le\frac{1+r^\top K r}{2}.
$$
These statements hold even on the boundary of the probability simplex. See [Gauge.lean](../../../lean/lean-4.34.1/Response/Regular/Gauge.lean).

## Conditioning on the centre

Write $\nu,\rho$ for the actual and reference star-pair laws, $c$ for their centre map and $r^0,\mu^0$ for the respective centre laws. Suppose $S$ is a nonnegative test positive on the support of $\nu$, on which $\rho$ is positive too. Suppose $\mu^0_a,G_a>0$ and $\sum_{c(\omega)=a}\rho_\omega S_\omega\le\mu^0_aG_a$. Then
$$
 \mathbb E_\nu\log S + D(r^0\Vert\mu^0)-\mathbb E_{r^0}\log G\le D(\nu\Vert\rho).
$$
Apply the scalar entropy inequality to $\nu$ and the subprobability measure $\rho_\omega S_\omega r^0_{c(\omega)}/(\mu^0_{c(\omega)}G_{c(\omega)})$. A centre unused by $\nu$ contributes zero. [Gibbs.lean](../../../lean/lean-4.34.1/Response/Regular/Gibbs.lean) proves the inequality without requiring any lower bound on the mass of a used centre.

## Reversal

For any nonnegative table $T$ positive on the sampled ports, let $Z_a>0$ and take $S_\omega=\prod_{j=1}^d T_{a_j b_j}/Z_{a_j}$. Suppose $H$ is the port law under $\nu$ and is symmetric. On its support require $R_{ab}>0$ and
$$
 H_{ab}/R_{ab}\le T_{ab}T_{ba}e^{e_{ab}}.
$$
Taking logs and interchanging orientations gives $D(H\Vert R)\le 2\sum H_{ab}\log T_{ab}+\sum H_{ab}e_{ab}$. The conditional inequality above now yields
$$
 \mathcal F\le -D(r^0\Vert\mu^0)
   +d\sum_a r_a\log Z_a+\sum_a r^0_a\log G_a
   +\frac d2\sum_{a,b}H_{ab}e_{ab}.
$$
This is [directional_bound](../../../lean/lean-4.34.1/Response/Regular/Reversal.lean). Here $R_{ab}=K_{ab}\mu_a\mu_b$. At unmodified pairs take $T_{ab}=M_{ab}/(r_aK_{ab}\mu_b)$ on the positive support. Then one may take $e_{ab}=0$ by cancellation and the product bound. The row normalization is $Z_a=\sum_b M_{ab}/r_a$ on used rows. Set unused row normalizations to one. Before exceptional-row modifications, $\log z\le z-1$ and the weighted-mass inequality give the coefficient $t/6$ in (8).

The paper uses a different test on exceptional rows. The last term in the displayed inequality retains the exact cost of their product defect. The upper estimates of that cost, the change in row masses and the conditional normalizers are further inputs, detailed in Warning II. The finite identities alone give no upper bound on a pinned normalizer.
# Low-overlap uniqueness for the actual star laws

[uniform_low_overlap](../../../lean/lean-4.34.1/Response/Regular/LowOverlap.lean) proves [Warning II (1)](WARNING-LOW.md). For each fixed real window constant $C$ and fixed $0<\eta\le10^{-22}$, eventually in the integer colour count $k$ the following holds simultaneously for every integer $n$ with $|n-2k\log k|\le C\log k$ and every fixed-point solution in the bracket. Each full star has $d=n+1$ slots.

The variable $\nu$ is a nonnegative joint law of two valid labelled stars, with both marginals equal to the specified planted star law. Its port table $H$ is symmetric. Under the hard-hard centre overlap cap $\eta/(k-1)$,
$$
 D(\nu\|\pi^{\otimes2})\le \frac{d}{2} D(H\|H^\circ)
 \quad\Longrightarrow\quad \nu=\pi^{\otimes2}.
$$
In the code each divergence is written as a sum of $x\log(x/y)-x+y$. This is the usual divergence on probability tables because the linear terms sum to zero. Incompatible port entries have zero mass. No row estimate is an input to the theorem.

## The last entropy payment

Write $w(b)$ for the number of wildcard coordinates of $b$. For any fixed cell $a$, the function
$$
 b\mapsto w(b)-\mathbf 1_{\{b=a\}}
$$
cannot decrease under a mask that replaces some hard letters with wildcards. Indeed the point stays fixed or gains at least one wildcard. Taking expectations over a uniform omitted slot gives, for every cell,
$$
 r_a \le r^0_a +
 2\left(\frac{1-kp}{q}-\frac{Y(p,k,d)}{Z(p,k,d)}\right)
 \le r^0_a + \frac{10^{-15}}k
$$
for large $k$. This uses the exact one-coordinate port and centre laws, and their scaled limits $1/2$. It requires no estimate on correlations between switches.

Suppose a mixed cell has $r_a>10^{-7}/k$. Then $x=r^0_a\ge10^{-8}/k$ while $0<y=\mu^0_a\le8/k^2$. As $x/y\ge k/10^9$, the corresponding cost is at least $x\log(k)/2$ eventually. All other costs are nonnegative. In particular
$$
 \frac{k D_0}{64}\ge10^{-12}\log k.
$$
This pays for the [exceptional endpoint](WILD-ENDPOINT.md). If there is no such cell, [the mixed profile](WILD-PROFILE.md) proves regularity. Inserting the payment in [the exceptional criterion](SCALES.md) with $t=10^{-20}$ and the fixed coefficient $20000000$ proves the claim.

## Scope

This proves the local information inequality, which concerns finite star laws in a uniform large-$k$ window. The graph counting argument also needs the conditioning and moment limits, planted restrictions and control of the other overlap regions. The theorem does not assert a random graph colouring result on its own.
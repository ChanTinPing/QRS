# Global minimization by a single small fixed point

This is an alternative to the classification in [ER I, §3](ER-OPTIMIZER.md). It gives an explicit sufficient range for the variational reduction. The range is deliberately conservative. It does not specify where the random graph theorem starts.

**Theorem** ([Lean](../../../lean/lean-4.34.1/Response/ER/Minimum.lean)). Let $k\ge10000$, $\log k\ge128$ and $(2k-1)\log k-2\le d\le (2k-1)\log k$. There is a unique fixed point $P_*$ of $T_d$ with mean at most $2/(k-1)$, and
$$
\min_{P\in\mathcal P([0,1])}\Phi_d(P)=\min\{0,\Phi_d(P_*)\}.
$$

The all-wildcard law gives zero. The existence of a minimizer and the fixed-point property are proved in [the first variation argument](FIRST-VARIATION.md). The [small branch](SMALL-BRANCH.md) supplies $P_*$. To conclude, we only need to locate any minimizer whose value is strictly negative.

## Low hard-colour probability

Write $t=1-\mathbb E_P U$, $a=d/(k-1)$ and $D\sim\mathrm{Poisson}(d)$. Conditional on the list of parameters, $Z$ is the probability that at least one colour is missing. Set $\rho=(1-1/k)^{-1}$. Since $Z\ge\rho^{-D}$,
$$
-\log Z\le (1-Z)/Z\le \rho^D(1-Z).
$$
Weighting by $\rho^D$ changes the Poisson mean to $d\rho$ and contributes the normalizer $e^{d(\rho-1)}=e^a$. With this new mean, each hard colour occurs a Poisson number of times with mean $at$, independently. Equivalently, expand the finite inclusion–exclusion formula and sum each term with the Poisson generating function. Thus
$$
\mathbb E[\rho^D(1-Z)]=e^a(1-e^{-at})^k.
$$
The [formal identity](../../../lean/lean-4.34.1/Response/ER/Tilt.lean) allows an arbitrary tilt. The [log bound](../../../lean/lean-4.34.1/Response/ER/Low.lean) uses it at $\rho$.

For $0\le t\le1/4$ retain two factors and estimate the others exponentially,
$$
e^a(1-e^{-at})^k\le e^a a^2 t^2\exp[-(k-2)e^{-at}]\le t^2/2 .
$$
Indeed $a\le3\log k$, and $k e^{-at}\ge k^{1/4}\ge16\log k$. The edge term contributes at least $dt^2/(2k)\ge t^2/2$. Hence [the objective is nonnegative](../../../lean/lean-4.34.1/Response/ER/LowRange.lean) throughout this range, even without a fixed-point assumption.

## The remaining laws

The [tangent estimate](../../../lean/lean-4.34.1/Response/ER/Middle.lean) gives strict positivity for $1/4\le t\le3/4$. Suppose now that $t>3/4$ and $P$ is a fixed point. With $s=1-t$, the product bound gives
$$
s\le (k-1)\exp[-d(1-s)/k].
$$
First use $s\le1/4$ on the right to get $s\le k^{-1/4}$. Since $16s\log k\le1$, substituting back gives $s\le2/(k-1)$. This is the [bootstrap step](../../../lean/lean-4.34.1/Response/ER/Classify.lean). The fixed point is therefore $P_*$. Testing both $P_*$ and the all-wildcard law proves the displayed minimum.

# The null-side sign test is a radial comparison with one exceptional direction per count

**Correction to 2cb94665: the old (5) is withdrawn.** Full revelation on the largest priors need not maximize the moments under a variance budget. Taylor at the upper atom does not give equality on the second atom. Use the conditional two-point construction and the concave budget in §2 below. The curvature and radial comparisons did not depend on that choice of envelope.

**3-SAT sign XI.** This is the no-information counterpart of [II](STATIONARY-GAP.md), now in the one-channel problem of [South XXVI](../planting/ONE-CHANNEL.md). It gives a test from a **single variance cap**, requiring only two scalar inequalities on an interval and a sequence of explicit harmonic means. No numerical range for those tests is asserted here. In particular this is not a proof of the remaining sign. We give the direct radial calculation on the one-cut space; the corresponding hierarchy calculation is [South XVIII §4] (ACTIVE-PLACEMENT.md, earlier work).

## 1. The reversed curvature inequality

Use the stationary selected scalar prior, $c_i=EX^i,\lambda=3\alpha_\star/2$, and assume the posterior law $E[P\mid X]=X$ is stationary for [WS](../derivative/WEAK-SPLIT.md). On the lattice $s\ge2,t\ge0$, with counting weight $1/[s(s-1)]$ as in [I](ONE-SIDED.md), write
$$
 N=s+t,\quad n=c_N,\quad m=E P^sX^t,\quad v=m-n,\qquad R=m^2-n^2 .
$$
Thus $n$ and $m$ here are **site** moments, $R$ is an increase of **pair** moments. All inner products are in this lattice weight.

Let $K$ denote the derivative at no information of the posterior moment output with respect to **warning intensity moments** (rate included in the intensity, so not in $K$). It is a positive self-adjoint contraction, explicitly computed below. Choose $a>0$ and $0<b<1/2$ with
$$
 \int_0^1(1-u)e^{ku}\,du\le a+b\int_0^1e^{ku}\,du\qquad(k\in\mathbb R). \tag{1}
$$
For instance take $a=1/6,b=1/3$ by II §1 at zero; a useful alternative is tangency at a small **negative** $k$. Then
$$
 \frac{\Phi}{\lambda}\le 2\lambda a\langle R,K R\rangle
 -\int_{\rm lat} v^2\left[2n+\tfrac43 v-2b(m+n)\right].              \tag{2}
$$
Indeed, randomize each pair independently along the segment with moments $n^2+uR$. Let $S(u)$ be the tilted star information $E[(W/w)\log(W/w)]$ as in WS. If $q_u$ denotes the updated site moments, then $S'(u)=2\lambda\langle R,q_u\rangle$. To see this, mark a pair and integrate the extra tilt $(1-Zp)/(1-zx)$, where $(x,p)$ is the old opposite-oriented prior and posterior under its old tilt and $(z,Z)$ the inserted pair prior and report. Terms independent of the report or linear in it cancel; expand $(1-Zp)\log(1-Zp)$ and $(1-zx)^{-1}$. This argument also works for arbitrary report perturbations preserving each warning's prior mean. Integrability follows from $E(1-X)^{-1}<\infty$, the Poisson moments and the bound of the conditional star entropy by $-\log w$. Here $q_0=n$, $q_1=m$ by stationarity.

By [III](TWO-MELLIN.md), $S''$ is a positive mixture of exponentials: in that proof $S$ differs from the one-sided squared energy by an affine function of the warning moments (I §1). Both ends can be arbitrary report laws with the given prior means, and the complex exponent is affine along the pair segment. In particular, writing $\mathcal V$ for III's complex isometry on the lattice,
$$
 S''(0)=2\lambda^2\langle R,KR\rangle,\qquad
 \langle R,KR\rangle=2\int e^{2\lambda(\Re M_N-1)}
                          (\Re\mathcal V R)^2\,d\omega,             \tag{3}
$$
where $M_N$ is the character of a null pair (the subscript denotes null, not a count). This defines $0\preceq K\preceq I$ by III. Applying (1) to $S''$, subtracting the clause term $(4\lambda/3)\int_{\rm lat}(m^3-n^3)$, gives (2).

In particular a sufficient strict test away from $v=0$ is that
$$
 2\lambda\langle R,KR\rangle <\int_{\rm lat} R^2/w,\qquad
 w=\frac{a(m+n)^2}{2n+4v/3-2b(m+n)} .                             \tag{4}
$$
For tangency at zero $w=(m+n)^2/(4m)=n+v^2/(4m)$: the penalty above the null norm is **second order**.

## 2. A separate sharp envelope for each coordinate

Suppose $E(P-X)^2\le d\le E X(1-X)$. Let $\delta(x)=\operatorname{Var}(P\mid X=x)$, $r(x)=x-\delta(x)/(1-x)$, and $G_s(y)=\sum_{i=1}^{s-1} y^i$. Then
$$
 m_{s,t}\le M_{s,t}:=c_{t+1}
 - \inf \left\{ E[X^t(1-X)G_s(r(X))]:\ 0\le r(X)\le X,\
                      E[(1-X)(X-r(X))]\le d\right\}.              \tag{5}
$$
Indeed under the conditional law weighted by $(1-P)/(1-x)$ the mean is $r(x)$. Since $P-P^s=(1-P)G_s(P)$, Jensen gives the bound. It is attained for any prescribed profile by giving posterior $r(x)$ probability $(1-x)/(1-r(x))$ and posterior one the residual probability. This law has mean $x$ and conditional variance $(1-x)(x-r(x))$.

The budget optimization is convex in $r$. For every $L\ge0$, a certified upper bound on $M_{s,t}$ is
$$
 c_{t+1}+L d-E\left[(1-X)
      \min_{0\le y\le X}\{X^tG_s(y)+L(X-y)\}\right].
$$
For $s>2$ and $X>0$ the minimizer is the solution of $X^t G'_s(y)=L$ clipped to $[0,X]$, varying continuously with $L$; at $X=0$ take zero. Thus a suitable price exhausts the budget (or take an endpoint), proving attainment of (5). For $s=2$ the objective is linear and partial allocation at the price cutoff suffices. For $t=0$ one common clipped level $r(x)=\min(x,r_*)$ maximizes all such moments, but there need not be a simultaneous optimizer across different $t$. We do not claim a score extremum for this family.

In (4) the denominator is affine and strictly positive on $m\ge n$. A square divided by a positive affine function is convex. Hence $w\le W_{s,t}$, the maximum obtained at $m=n$ and $m=M_{s,t}$. One may use any upper bounds on (5) in this prescription.

## 3. A direct radial decomposition

Use the scalar two-list law of [IX](HARD-ESCAPE.md), with $U,V,C$ denoting positive, negative and free probabilities. Set
$$
 g_+(p)=(U+pC)/(1-pV),\quad g_-(p)=(1-p)V/(1-pV).
$$
Write $G(p,x)_{s,t}=s(s-1)p^{s-2}x^t$ for $0<p,x<1$. Then
$$
 K G(p,x)= E\sum_{\pm}
      \frac{D_\pm^2}{(1-pV)^3(1-xV)}
           G(g_\pm(p),g_\pm(x)),\quad
 D_+=(1-U)(1-V),\quad D_-=V(1-V).                                 \tag{6}
$$
Here both terms are essential. Keeping just conjugate thinning would miss the second one.

For details on identification of the operator, one can perturb independent warning reports conditionally on their fixed prior. Differences with zero conditional mass and first moment span a dense set of directions: locally restrict the prior to a neighborhood of $x$, and put a centered second difference at $p$ on the report axis. The two signs of this difference can each be completed by the same residual law to a probability of the given mean after scaling by a sufficiently small constant. The prior product has full support by VIII §1 or the elementary support argument (a single positive pair and no negative warnings yields iterated squaring of a supported interior point, then arbitrarily many identical small pairs give a dense set). Divide by the neighborhood mass and the squared difference spacing and take the limits inside compact subintervals. This gives $G(p,x)$ in lattice norm. These vectors are total by power series. The same construction justifies extension of III's isometry from the span of report vectors to the whole space.

Differentiate $S$ first in an arbitrary such test direction, then in the perturbed input direction at null. The mixed derivative from (3) follows by polarization on the triangle of null and the two perturbed laws. From the marked formula for $S'$ the second derivative instead inserts a warning into the old scalar star. Its output moment integrand at either orientation is
$$
           \frac{1-pV}{1-xV}\,g_\pm(p)^s g_\pm(x)^t .
$$
Taking the second difference limit in $p$ gives (6) paired against each test. Equivalently the output is differentiated on finite coordinates first. To justify the density argument, marked differences of a fixed order in the **mixture** have moment absolute value bounded by $E[C(1+L)^2 X_o^t]$ with $L$ the star size, $X_o$ the scalar output at the original priors, since every assignment of report laws integrates its tilt to one. This is square summable in lattice norm by Cauchy–Schwarz and the scalar inverse moment. Thus mixed pairings identify the derivative as an element of the lattice, and after taking the input second differences one needs only coordinatewise convergence in (6), immediate from the compact input denominators.

Let $\mathcal V_j$ now denote the closed span of the diagonal evaluations $\partial_p^a G(p,x)|_{x=p}$ (partial derivative **before** identifying variables), $0\le a\le j-2$. Set $\mathcal V_1=0$. By (6), each $\mathcal V_j$ is invariant under $K$, hence reducing. Indeed differentiating introduces only lower orders and the new factor $g_\pm'(p)^{j-2}$ at the highest order. Differentiation under the expectation is legitimate in norm. Indeed both maps are holomorphic self-maps of the disk as in South XVIII; on the complex bidisk the norm of $G(p,x)$ is $\sqrt2/(1-|p|^2)^{3/2}(1-|x|^2)^{1/2}$. The prefactor has modulus $|g_\pm'(p)|^{3/2}|g_\pm'(x)|^{1/2}$, so Schwarz–Pick bounds each term by the original norm. Analytic continuation and Cauchy estimates on compact subdisks justify differentiating.

Put $H_j(p)$ equal to the projection of the highest partial derivative to $\mathcal V_j\ominus\mathcal V_{j-1}$. As $p$ varies this spans that difference. At each count $N\ge j$ the derivative has the common monomial $p^{N-j}$ times the vector $s(s-1)(s-2)_{\underline{j-2}}$, with the falling factorial convention. Coefficient extraction separates the counts, so orthogonal projection is per count. Thus their differences exhaust the space, and for any finite nonnegative measure $\nu$ on $[0,1]$ with $l_N=\int b^N d\nu(b)$, writing $M_l$ for diagonal multiplication by $l_N$,
$$
 KH_j(p)=E\sum_\pm g_\pm'(p)^j H_j(g_\pm(p)),\qquad
 M_l H_j(p)=\int b^j H_j(bp)\,d\nu(b).                             \tag{7}
$$
In particular $j=2$ has just the vector proportional to $s(s-1)$ at each count. The following scalar tests suffice.

## 4. Two scalar supersolutions and a harmonic mean

For $i=2,3$ choose finite positive measures $\nu_i$ on $[0,1]$ with positive moments $l_{i,N}$. Suppose some $h_i\ge1$ finite at every $0\le p<1$ satisfies
$$
   2\lambda\int E\sum_\pm |b g_\pm'(bp)|^i h_i(g_\pm(bp))\,d\nu_i(b)
        \le \rho_i h_i(p),\qquad \rho_i<1.                        \tag{8}
$$
Then $2\lambda K$ is bounded above by $\rho_2 M_{l_2}^{-1}$ on the $j=2$ space and by $\rho_3 M_{l_3}^{-1}$ on its orthogonal complement, as quadratic forms. Indeed iterate (7) along paths as in South XVIII, testing on $M_l^{1/2}H_j(p)$ for the conjugated self-adjoint operator $2\lambda M_l^{1/2}K M_l^{1/2}$. On a path of length $d$ the extra power $j-i$ of the composed derivative is bounded by $(1-p^2)^{-(j-i)}$ from Schwarz–Pick. The inner product of $M_l H_j(p)$ with $H_j(y)$ is uniformly bounded in $0\le y<1$ at fixed $p<1$ by its polynomially bounded count coefficients. Norm exchanges at any finite depth follow from the analytic bounds above, or from $\|H_j(y)\|\le C_j(1-y^2)^{-j}$ by the same coefficients. Hence the diagonal matrix element of the $d$th power is $O_{j,p}(\rho_i^d h_i(p))$. The spectral theorem at even powers and totality prove the bound. Use $i=2$ for $j=2$ and $i=3$ for every $j\ge3$.

At each count $N\ge3$ use weights $\eta_s=s(s-1)/\sum_{r=2}^N r(r-1)$, $2\le s\le N$, and abbreviate $W_s=W_{s,N-s}$. The remaining sufficient conditions are $W_{2,0}\le l_{2,2}$, and at every $N\ge3$
$$
    \max_s W_s < l_{3,N},\qquad
       \frac{\sum_s\eta_s W_s/(1-W_s/l_{3,N})}
            {\sum_s\eta_s /(1-W_s/l_{3,N})}\le l_{2,N}.             \tag{9}
$$
In the normalized lattice basis the order-two unit vector $e$ has squares $\eta_s$. By (8), factoring out $\max\rho_i<1$, the required diagonal comparison is
$$
       l_3^{-1}I+(l_2^{-1}-l_3^{-1})ee^\top
                         \preceq\operatorname{diag}(W_s^{-1}).
$$
For $l_2\ge l_3$ it follows at once. Otherwise subtract the identity term and apply weighted Cauchy–Schwarz; the resulting rank-one inequality is exactly (9). This proves (4), hence strict negative score for every stationary nonnull channel under the variance cap. In (8) one may replace either instance of $\rho_i<1$ by $\rho_i=1$ provided (9) and the count-two bound are strict where needed.

**Scope and remaining work.** The endpoint expansion, simultaneous upper envelope and two-test reduction are exact. High moments with $t=0$ can be much worse than their prior values, which is why (9) averages within a count rather than using only the maximum. To exclude a specified variance interval one must still exhibit measures and functions meeting (8)–(9), or use sharper input than (5). No experimental population, finite truncation or numerical eigenvalue is used as such a certificate.
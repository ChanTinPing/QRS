# A stationary one-cut gap from integrating exponential curvature

**3-SAT sign II.** Continue [I](ONE-SIDED.md) at the selected scalar 3-SAT zero, with the unrestricted posterior problem of [WS](../derivative/WEAK-SPLIT.md). The inputs are scalar stationarity, finite inverse moment, $\lambda=3\alpha/2\in[6.40017,6.40018]$, and the first 36 moment boxes in [verify_gap.py] (verify_gap.py, earlier work). These are the rounded boxes from [South XVI §4](../planting/TRANSVERSE.md), with identification of the AV-selected scalar law a separate dependency.

**Theorem.** Let $X\sim\pi$ and $E[P\mid X]=X$ with $0\le P\le1$. Assume the channel is stationary for WS (4) and has score at least that of full revelation. Either $P\in\{0,1\}$ almost surely, or **both**
$$
 EX-\Pr(P=1)>.067,\qquad
 \sup_{s\ge2,t\ge0}\frac{E[(P-P^s)X^t]}{E X^{t+1}}>.4.             \tag{1}
$$
In particular, a different maximizing channel must pass both tests. The second test rules out channels with $\Pr(P=1\mid X)\ge .6X$ almost surely. We do not assume local maximality. This substantially enlarges the hard-atom exclusion of [the secant test] (SECANT.md, earlier work), not a weak-neighborhood claim. It does not determine whether some split scores strictly positively.

## 1. A sharp family of upper quadratures

Use $c_n=E X^n$, $c=c_{t+1}$ at $(s,t)$, $d=c-m$, $R=c^2-m^2=(2c-d)d$ and the lattice measure from I. Let $r_u,T_u$ be the interpolations from I §3, from full revelation to the given **pair** reports, and $g(u)=\|r_u\|^2$. The following upper bound holds at any posterior:
$$
   g(1)\le a\,g''(0)+b\,g'(1),\quad a=.190624,\quad b=.311722.       \tag{2}
$$
Here
$$
   g''(0)=2\lambda^2\|T_0R\|^2,\qquad
   g'(1)=2\lambda\int R\,d_{\rm out}.                              \tag{3}
$$
In particular the terminal derivative uses $T_1$, not the averaged operator of I.

**Curvature.** $g(0)=g'(0)=0$ and $g''$ is a positive mixture of $e^{ku}$, $|k|\le4\lambda$. To verify this lift the full and ordinary site channels to the two-level hierarchy $1,\theta=e^{-\epsilon}$ of WS §3. Interpolate their warning intensities linearly after forming pairs, with intensity-feature difference $\Delta a$. Take $g_\epsilon$ to be the vertex cost minus its tangent at zero on this segment, divided by $\epsilon$. By [HM (9)–(10)](../planting/HIERARCHICAL-MELLIN.md),
$$
 g_\epsilon'(u)=2\langle q_u-q_0,\Delta a\rangle_\xi/\epsilon,
 \qquad
 g_\epsilon''(u)=\frac{2}{\epsilon}\int
          |\mathcal U\Delta a|^2 e^{-2D_0}e^{2u(D_0-D_1)}\,d\sigma ,
$$
where $q_u$ denotes the output moments, $D_0,D_1$ are the endpoint spectral intensities in $[0,2\lambda]$ and $\xi$ is the finite-level test measure. The mixing masses are bounded uniformly as $\epsilon\downarrow0$: by the HM isometry they are at most $2\|\Delta a\|_\xi^2/\epsilon$. With $n$ top blocks, $\Delta a=0$ on all singletons, $|\Delta a|\le\lambda c_n^2$ on all tests, and the nonsingleton mass divided by $\epsilon$ is at most $1/\theta$ by WS. The resulting series is summable.

Take a weak limit of a subsequence of these positive measures on $[-4\lambda,4\lambda]$. By WS the only surviving terms of $g_\epsilon'$ have one block of size $s\ge2$ and $t=n-1$ singleton blocks with limiting weight $1/[s(s-1)]$. There $\Delta a=-\lambda R$, and $q_u-q_0\to-T_u^*r_u$: the posterior at this cut uses the mixture independently at each warning, its prior unchanged; the derivation in I §2 uses only that the report has the specified conditional mean. Fixed test convergence follows by conditioning on the finitely many slots as in WS; the total mass at each $n$ converges to the sum of these limiting weights. Hence $g_\epsilon'\to 2\lambda\langle r_u,T_u R\rangle=g'(u)$ by I §3. Here the norm derivative is legitimate: $T_uR$ varies continuously in $\ell^2$ by the Poisson pattern expansion (conditional on a count and a fixed pattern each operator is still a contraction by the adjoint argument). This identifies the integrated limiting mixture, proving the curvature statement and (3).

**Tangent.** Set $F(k)=\int_0^1 e^{ku}\,du$, $G(k)=\int_0^1 (1-u)e^{ku}\,du$. As $F$ increases, $G$ is concave in $F$: $G'/F'$ is the mean of $1-u$ under density proportional to $u e^{ku}$, with derivative minus the variance of $u$. So $G\le a+b F$ for all real $k$ when $b$ bounds $G'/F'$ at $k_0=2/5$ from above and $a$ bounds $G-(G'/F')F$ there from above. These are the constants in (2), checked with the degree-22 exponential polynomial and twice the next term. Integrate this inequality against the positive mixing measure.

## 2. Two Schur tests retaining the individual rows

At the full-revelation end the posterior survival is a bit of conditional mean equal to the scalar survival $A_0=\prod(1-X_iX_i')$. Thus $T_0$ acts separately on each $s$ by the same matrix
$$
   (Lv)_n=E[A_0 v_{1+\operatorname{Bin}(n-1,A_0)}],\quad n=t+1.
$$
This is $T_{J=1}$ of South XVI, not the scalar $J=0$ matrix. For a positive vector $v$, let $q_n=2\lambda c_n (L^*L v)_n/v_n$. Positivity and weighted AM–GM give
$$
                 2\lambda\|T_0 R\|^2\le\int q_{t+1} R^2/c.
$$
Apply this first on finite input supports, then by positivity. With stationarity $d_{\rm out}=d$, I (1) and (2)–(3) here give
$$
 \frac{\Phi-F_0}{\lambda}\le\int c d^2 H(q_{t+1},d/c),\qquad
 H(q,x)=a q(2-x)^2+2b(2-x)-2+\frac43 x.                           \tag{4}
$$
The polynomial is increasing in $q$ and convex in $x\in[0,1]$. In particular $q_n\le.961$ from South XVI's original vector suffices for the second conclusion in (1): both endpoint values at $x=0,.4$ are strictly negative.

For the first conclusion take the following vector divided by $10^4$, constant after entry ten:
$$
              10000,3730,2101,1574,1246,1022,888,888,888,888.
$$
Write $l_n,h_n$ for the two input moment bounds. Obtain $Q_n\ge q_n$ through $n=10$ by the recipe below, then use $Q_n=Q_{10}h_n/l_{10}$ for $10<n\le36$ and $Q_n=Q_{36}$ thereafter. Suppose $\delta=EX-\Pr(P=1)\le.067$. Then $d_{s,t}\le\min(c_{t+1},\delta)$ and, for each fixed $s$, $d_{s,t}$ is nonincreasing in $t$. Compute
$$
 B_n=\max\{H(Q_n,0),H(Q_n,\min(1,.067/l_n))\},\quad
 U_n=\begin{cases}h_n B_n&B_n\ge0,\\l_n B_n&B_n<0.\end{cases}
$$
The first 36 prefix sums of $U_n$ are all negative (maximum below $-9\cdot10^{-5}$), and $H(Q_{36},0), H(Q_{36},1)$ are negative. Thus at each $s$ the first 36 terms of (4) sum to at most $\sum_{n\le36}U_n d_{s,n-1}^2$, nonpositive by summation by parts and strictly negative if $d_{s,0}>0$; all later terms are nonpositive. Taking $s=2$ proves the strict loss except at full revelation.

## 3. Reproduction

Run **python verify_gap.py** with assertions enabled. All comparisons use standard-library rational arithmetic. Both vectors are checked. As in South XVI §3, $(L^*L v)_n=E(Lv)_{\tau_n}$ where $\tau_n$ is the time of the $n$th success with a fresh independent random success probability $A_0$. The right side is decreasing since $v$ is decreasing. Thus for any decreasing upper bounds $G_i$ on $(Lv)_{i+1}$, $0\le i\le10$,
$$
 (L^*L v)_n\le G_0+\sum_{i=1}^{10}(G_i-G_{i-1})
                               \Pr(\operatorname{Bin}(i,A_0)<n).
$$
This also justifies the tail beyond $n=10$. For upper bounds on the rows use lower bounds for these binomial tails. Expand the polynomials in $A_0$ by
$$
 E A_0^j=\exp\left(\sum_{i=1}^j(-1)^i\binom ji\lambda c_i^2\right),\quad j\le11.
$$
Collect linear terms in $\lambda c_i^2$ at common midpoints before bounding their signed sum. For midpoint exponent $D\le0$ and exponent radius $r<.1$, replacing $e^{D+\Delta}$ by $e_{52}(D)(1+\Delta)$ costs at most $2|D|^{53}/53!+e_{52}(D)r^2$, since $e_{52}(D)$ is an upper bound and $e^r<2$. Decimal output is diagnostic only.

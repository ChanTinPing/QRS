# A two-pole barrier for the moving real frame

**3-SAT sign XIV.** This replaces .65 in [XIII](MOVING-FRAME.md) by **.74**. With the same selected scalar law and moment inputs, let $X\sim\pi$, $E[P\mid X]=X$, and $Z=PP',\,z=XX'$ for independent copies. Write $m=EP^sX^t,\ c=c_{t+1}=EX^{t+1},\ d=c-m$ for $s\ge2,t\ge0$, and use lattice weight $1/[s(s-1)]$. Put
$$
 \kappa=2\lambda E\frac{\sqrt{1-Z}-(1-Z)}{\sqrt{1-z}}.
$$
For a [stationary posterior](../derivative/WEAK-SPLIT.md) we prove
$$
 \boxed{\quad EP^2\ge .368,\quad\kappa\le .74
      \quad\Longrightarrow\quad
      \frac{\Phi}{\lambda}\le -.00005\int_{\ell} c d^2.\quad}              \tag{1}
$$
The right side is strictly negative except at full revelation. No assumption on hard atoms is needed. The [checker](verify_poles.py) uses Python 3.10+ with assertions and NumPy integer arrays. All numerical inputs are rational; floats printed only for orientation. Use the checker of XIII as well for its unchanged shape bound, and [South XXVII](../planting/NULL-SURROGATE.md) (5) for its scalar data.

## 1. Why a field inequality pays for a real quadratic form

Let $K_\gamma=\mathcal U^* w_\gamma \mathcal U$ in the notation of XIII, $C$ multiplication by $c$. We prove, for $\kappa\le.74$,
$$
           \|2\lambda C^{1/2} K_\gamma C^{1/2}\|\le1.954.                \tag{2}
$$
The crucial point is to retain the nonconjugate part of the curvature rather than doubling the complex norm.

Use $R_f(x,y)=\sum f_{s,t}x^{s-2} y^t$ on $0\le x,y<1$. Draw two independent Poisson arms, each with mean $\lambda$, with prior survivals $a,b$ given by products of $1-z$ and posterior survivals $A,B$ by products of $1-Z$. Write
$$
 w=a+b-ab,\quad (U,V,F)=((1-a)b,(1-b)a,ab)/w
$$
and similarly $W,u,v,f_0$ for the posterior. Use the tilted law $W/w$ for the old star and independently draw $Y\sim\pi$. Put
$$
 x_+=\frac{v+xf_0}{1-xu},\quad x_-=\frac{v(1-x)}{1-xv},\qquad
 y_+=Y\frac{V+yF}{1-yU},\quad y_-=Y\frac{V(1-y)}{1-yV}.
$$
For $L=2\lambda K_\gamma C$ we have $R_{Lf}=\mathcal D R_f$, where
$$
 \mathcal D H(x,y)=2\lambda E_{\rm tilt}\,Y\left[
 \frac{(1-u)^2(1-v)^2 H(x_+,y_+)}{(1-xu)^3(1-yU)}
 +\frac{v^2(1-v)^2 H(x_-,y_-)}{(1-xv)^3(1-yV)}\right].                 \tag{3}
$$
Zero weights mean zero terms. This is [North III (4)](../estimates/STIELTJES.md) with a **fully revealing sibling**, at the **actual** old star, not a full old star.

Here are details of the identification. For an elementary vector $v_0=[p-p^s]b_0^t$, $b_0<1$, independently add a Poisson intensity $\epsilon$ per sign with prior $b_0$, comparing a posterior report of mean $p$ that is always $p$ to a Bernoulli report of probability $p$. This formal mark need not be calibrated. To avoid using any tilt for an uncalibrated law use instead at prior $b_0\in(0,1)$ a common small mass $\delta>0$ of the indicated report, and the rest at Bernoulli of probability $(b_0-\delta p)/(1-\delta)$; divide the difference by $\delta$. Thus both laws used are calibrated. Take $b_0=0$ by continuity.

The signed derivative of the **output deficit** (constant minus moments) with respect to that insertion is $K_\gamma v_0$. Indeed [I (3)](ONE-SIDED.md) gives output deficit $T^*r$ also for the augmented arms. In the complex frame of [North V §1](../estimates/MIXED-SQUARE.md), $T$ has multiplier $S=e^{\lambda(M-1)}$ and $\mathcal V r=S-S_F$, where $S_F$ is based on binary reports. For the difference derivative, $\dot S=S\mathcal V v_0$ and $\dot S_F=0$. Pairing against $h$, take the real part of the integral of
$$
 |S|^2(\mathcal V v_0+\overline{\mathcal V v_0})\overline{\mathcal V h}
    -S_F\overline{S(\mathcal V v_0)(\mathcal V h)}.
$$
The last integral vanishes by inner-coordinate nonconjugate orthogonality since $S_F$ depends only on the outer coordinate, and $S\mathcal V v_0=\mathcal V(Tv_0)$. The first is exactly the form for $K_\gamma$. The differentiations use bounded single-mark multipliers at fixed positive prior survival and finite norm of the mark vectors. Alternatively expand by the added Poisson count: conditional on $n$ extra marks the deficit's norm is bounded by a constant times $(1-b_0)^{-n/2}$ by the geometric $t$ sum and the expected reciprocal prior survival of the old arm.

Now $Cv_0=E Y[p-p^s](Yb_0)^t$. Applying North's rational insertion calculation at prior $Yb_0$ gives (3), with the same sign change in both input and output deficits. The generating fields have $|R_f(x,y)|\le\sqrt2\|f\|(1-x)^{-3/2}(1-y)^{-1/2}$ by Cauchy–Schwarz. In (3) this is integrable since $y_\pm\le Y$ and the $(1-x_\pm)^{-3/2}$ factors cancel as below. This justifies continuity in $b_0$, averaging, and extension from the dense span to all lattice vectors.

It suffices to prove
$$
 \mathcal D\Psi\le1.954\Psi,\qquad
 \Psi(x,y)=(1-x)^{-3/2}h(y),                                       \tag{4}
$$
for a bounded $h$ bounded away from zero. Indeed elementary $R_{v_0}$ are nonnegative and bounded by multiples of $\Psi$. By positivity the same holds for $R_{L^n v_0}$ at cost $1.954^n$. The identity
$$
 \langle C v_0,L^n v_0\rangle
     =E Y\int_0^1 \min(p,x)(1-\max(p,x)) R_{L^n v_0}(x,Y b_0)\,dx
$$
follows by integrating monomials and extending by the field bound. Its right side is $O_{v_0}(1.954^n)$. The left side is the $n$th spectral moment of the positive self-adjoint operator in (2) tested at $\sqrt C v_0$. These test vectors span densely (each $c_{t+1}>0$), proving (2).

## 2. Removing the posterior pole

Set
$$
 g(y)=\sum_i\frac{G_i}{1-Q_i y},\qquad
 Q=(0,.2,.54,.56,.99),\quad G=(.48806,.06759,.15818,.28277,.00340),
 \qquad h(y)=\sum_{j=0}^{399}
      \frac{\sum_i G_i Q_i^j}{\overline c_{j+1}} y^j.
$$
Here $\overline c_k$ interpolates linearly between the upper moment boxes of South XVI (a valid upper bound by convexity). Thus $E Yh(Yy)\le g(y)$; $1\le g\le1.9$ and $g'(0)<.261$.

Interchange orientations in the second term of (3) only. Write
$$
 l=\frac{1-u}{1-xu},\quad D=1-y,\quad
 p=\frac{U(1-y)}{1-yU},\quad q=\frac{V+yF}{1-yU}.
$$
The latter are the two hit probabilities for prior arms $a,Db$. Using $1-x_+=(1-v)(1-x)/(1-xu)$ and, after interchange, $1-x_-=(1-u)/(1-xu)$, and including the tilt, we get
$$
 (1-x)^{3/2}\mathcal D\Psi(x,y)
 \le 2\lambda E\frac{\sqrt{AB}}{w(1-yU)}
      [l^{3/2}g(q)+(1-l)^{3/2}\sqrt{1-A}\,g(p)].                    \tag{5}
$$
Here and below the arms are **untilted**. Degenerate arms follow by direct substitution in the zero-weight convention.

The bracket is convex on $1-u\le l\le1$. Its left endpoint is convex in $0\le u\le1-A$, so the only values to test are $g(q)$ and $A^{3/2}g(q)+(1-A)^2g(p)$. Both are at most
$$
 g(q)+\alpha(1-\sqrt A)(g(p)-g(q))_+,\qquad \alpha=1.073.
$$
Indeed if $g(p)>g(q)$, write $t_0=\sqrt A,\ \rho=g(q)/g(p)\ge10/19$. The ratio to bound is
$1+t_0-(1+\rho)t_0^2/(1-\rho)-t_0^3/(1-\rho)$, checked at $\rho=10/19$ by Bernstein subdivision. If $g(p)\le g(q)$ the claim follows from $A^{3/2}+(1-A)^2\le1$.

For $t=.27$ put
$$
 B(p,q)=1+\frac1{1-t(p+q)}-\frac1{1-tp}-\frac1{1-tq},\qquad
 \beta=\frac{g'(0)(1-t)^2}{t^2(2-t)} .
$$
Since $p+q\le1$,
$0\le\beta B\le g'(0)pq\le\min(g(p)-1,g(q)-1)$:
combine denominators and use $(1-tp)(1-tq)\ge1-t(p+q)$. Hence replace $(g(p)-g(q))_+$ above by $g(p)-1-\beta B$.

## 3. Extra arms and one common supremum

Let $a_0,b_0$ be two usual prior arms. Define extra factors $r,s$ as independent products, each of $\operatorname{Pois}(\kappa/2)$ factors $1-z$ sampled from the pair distribution reweighted by
$$
 J(z)=\frac{E[\sqrt{1-Z}\mid z]-(1-z)}{\sqrt{1-z}}\in[0,1-\sqrt{1-z}].
$$
When $\kappa=0$ no extra factors are needed. Splitting a Poisson product via $E[\sqrt{1-Z}\mid z]=1-z+\sqrt{1-z}J(z)$ gives
$$
 E[\sqrt A f(a)]=e^{\kappa/2}E[a_0\sqrt r f(a_0r)].
$$
For $\sqrt A-A$ instead, require the extra list nonempty on the right. For the other arm use $s$.

For $i=0,1$, $r,D\in(0,1]$ define
$$
 F_i(r,D)=12.80036\,E
  \frac{\sqrt{rD}\,a_0b_0}{w'}
   \left[g(q)+i\alpha(g(p)-1-\beta B(p,q))\right]                     \tag{6}
$$
where now $w',p,q$ denote compatibility and the two hit probabilities of $ra_0,Db_0$. Multiply (5) by $\sqrt D$, split according to which lists are nonempty, and use $T=.44774\ge e^{.37}-1$. The two singly nonempty cases have the **same** conditional law of the extra factor. It suffices to check
$$
 F_0(1,D)+T\sup_{r\le1}[F_1(r,D)+F_0(1,rD)]
       +T^2\sup_{r\le1,\,v\le D} F_1(r,v)
       \le1.954\sqrt D\,h(1-D).                                      \tag{7}
$$
All suprema above are over strictly positive arguments. We will use this for $D$ not too small.

The last supremum is attained or approached on $r=1$ or $v=D$. Indeed increasing both arguments by a common scale, the logarithmic derivative of the prefactor in (6) is the free probability $C'$, and the derivatives of $p,q$ in log scale are $-C'(1-p),-C'(1-q)$. Now $g(x)-(1-x)g'(x)\ge1-g'(0)$ term by term, and $B$ is nondecreasing in each variable by its power series. Thus the derivative of the integrand is nonnegative since $1-g'(0)-\alpha(g'(0)+g'(0)/4)>0$.

For small $D$, use (5) directly: the bracket there is bounded by 1.9, and $w(1-yU)\ge a$. The bound on its right side is then at most
$$
           12.80036\cdot1.9(1+T)^2\cdot1.44\cdot .31 .
$$
Indeed $E b_0=e^{-\lambda c_1^2}<.31$ and
$$
 E r^{-1/2}\le\exp[\lambda E(1-\sqrt{1-z})^2/\sqrt{1-z}]
 \le\exp[\lambda E(z^2/(1-z))/4]<1.44
$$
by South XXVII (5), since $E(1-z)^{-1}<1.41$. With $R=63/64,\ L_0=128$ the checker verifies $1.954 h(1-R^{2L_0})$ exceeds this price, covering $D\le R^{2L_0}$.

## 4. Uniform scalar oracle and arithmetic

Use the single scalar kernel
$$
 Z_0(r,D)=E\frac{\sqrt{rD}\,a_0b_0}{ra_0+Db_0-rDa_0b_0}.
$$
Writing $v(k)=E a_0(1-a_0)^k$ gives $Z_0=\langle\sqrt r J_r v,\sqrt D J_D v\rangle$ with $J_r$ binomial thinning on nonnegative indices; $\sqrt r J_r$ is a contraction by the column sums. Hence $Z_0\le\|v\|^2=1-2c_1<.142$. Replace the arms by the 62 atoms of South XXVII (5), using weights normalized by their sum. The resulting $v$ differs in norm by at most
$$
       2\lambda\cdot9.9\cdot10^{-7}+2\cdot8.3\cdot10^{-8}<1.29\cdot10^{-5}.
$$
Indeed the vector for a single factor is the first difference of its hit moments; for products use $v_{LM}=E[LJ_L]v_M$ and telescope, averaging over the Poisson length, before replacing the whole surrogate arm. Both norms are below .377, so **every** $Z_0$ incurs at most $9.73\cdot10^{-6}$ error.

For clarity, after factoring out the rate, the term $1/(1-Qq)$ uses $Z_0((1-Q)r,D)/\sqrt{1-Q}$ and $p$ exchanges the two scalings. The term $1/(1-t(p+q))$ uses $Z_0(lr,lD)/(1-t)$ with $l=(1-2t)/(1-t)$, by direct denominator expansion. The checker combines coefficients, including rate, with absolute sums below 17 and 125 for $F_0,F_1$. With either log argument varying, each scalar second derivative is bounded by $.142/4$: for a single pair the second derivative divided by the kernel is $1/4-2u(1-u)$ for $u\in[0,1]$, since one denominator variable is affine in that argument before taking logs.

Here are details of the grid certificate.

* Use $r=R^{2i},D=R^{2j}$ with $0\le i\le N=384,\ 0\le j\le L_0$. Also tabulate $F_0(1,R^{2j}),F_1(1,R^{2j})$ through $N+L_0$. Smaller $r$ in the single-list sum or in $F_1(r,D)$ costs less than .30 in total: bound the bracket of (6) by $1+.9\alpha<1.97$ by convexity and $p+q\le1$, and $Z_0$ by $.31\min(\sqrt{r/D},\sqrt{D/r})$. This also covers $F_1(1,v)$ below its grid. The checker ensures every endpoint maximum includes an upper bound above .30.
* For each shifted $Z_0(c r,e D)$ evaluate the reciprocal of
$\sqrt{c r/(eD)}/b_0+\sqrt{eD/(c r)}/a_0-\sqrt{c e rD}$.
Floor the three terms at scale $10^7$ by integer square root. Subtract one or add two units for lower or upper denominators. Positive terms are capped at $10^{16}$ scaled units for the lower denominator; in a potentially capped cell the lower contribution uses zero. Round product probabilities at scale $10^{10}$ and coefficients upward at scale $10^6$, taking the kernel bound in the appropriate direction. The positive scaled denominator for division is at least $10^7-3$; the sum of the rounded weights is at most $10^{10}+62^2$ before division. Each kernel sum at scale $10^{10}$ is below $10^{10}+10^4$ including division rounding. The explicit size assertions keep every NumPy operation within signed 64-bit range; pure Python integers handle rational and root operations.
* For log-grid spacing $\Delta=-2\log R<.032$ interpolation costs at most $.142(.032)^2/32$ per scalar per argument, by the second derivative and linear interpolation remainder. Charge one argument for $F_0(1,D)$ and two for each other term, including $F_0(1,rD)$ since its log is a sum. For fixed $D$ take the maximum of the single-list sums at the same $r$ node. For the two-list term take the larger of the $r$-node maximum and the suffix maximum of $F_1(1,v)$ over $v\le D$. To interpolate the latter between $D$ nodes, write $v=sD$ at fixed $s$; interpolate in $\log D$ first and, at the endpoints, interpolate $sD$ on the one-variable grid. Thus separate endpoint maxima and the two-argument charge are valid even when the maximizing indices change.
* Interpolate the right side downward on each log interval $[D_-,D_+]$. The upper second derivative bound used for $\sqrt D h(1-D)$ is $\sqrt{D_+}[h(1-D_-)/4+D_+^2h''(1-D_-)]$, dropping the nonpositive first-derivative term. Horner evaluations use directed integer rounding at $10^{16}$. The smallest final slack in (7) exceeds .0076.

## 5. Finish

Apply the negative square in XIII §3 with $q=.9036$ and
$$
 a=.066910,\quad b=.570841,\quad r=.118672,\quad
 \theta=.75,\quad\eta=.115608 .
$$
The checker verifies $\theta q+\eta\,1.954<q$, the same exponential inequality by Bernstein subdivision, and the two endpoint coefficients after the shape estimate of XIII §2. Both are below $-.00005$. This gives (1). The only posterior assumption in (2) is calibration and the stated bound on $\kappa$; the second-moment cutoff enters the shape argument and stationarity enters the negative square.

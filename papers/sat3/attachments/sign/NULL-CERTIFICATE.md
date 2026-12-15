# A certified no-information gap up to posterior second moment .315

**3-SAT sign XII.** This completes a nonlocal range of [XI](NULL-RADIAL.md) (use the corrected version). Take the selected stationary scalar input, the moment boxes and inverse-moment bound $E(1-X)^{-1}\le5$ of [South XVI §4](../planting/TRANSVERSE.md), and $6.40017\le\lambda\le6.40018$. Their identification with the AV-selected law is an inherited dependency. For the posterior update and score of [WS](../derivative/WEAK-SPLIT.md) we prove:
$$
 \boxed{\qquad \gamma=T\gamma,\quad P\not\equiv X,\quad E P^2\le .315
                  \quad\Longrightarrow\quad\Phi(\gamma)<0.\qquad}       \tag{1}
$$
No local maximality or atom hypothesis is needed. The null endpoint itself has $EP^2=EX^2\simeq.26726$ and score zero. See [South XXVI](../planting/ONE-CHANNEL.md) for the proposed reduction from the threshold to the all-channel sign. This note does **not** prove that sign beyond (1).

The [checker](verify_null.py) uses Python 3.9+ with assertions, no external packages; run it directly. The dual coefficients are data, not trusted optimization results. I describe the analytical reductions and the entire unbounded tail below.

## 1. Two posterior bounds, one of them using the opposite sign

As in XI put $N=s+t,\ n=c_N=EX^N,\ m=EP^s X^t$ for $s\ge2,t\ge0$. Write $\mu=c_1$. For $t\ge1$ the following coarse version of the corrected XI (5) is convenient. If
$$
 d_t\ge E[X^t\operatorname{Var}(P\mid X)],\quad
 a_t\le (c_{t+1}-c_{t+2}-d_t)_+,\quad b_t\ge c_t-c_{t+1},
$$
with $0\le a_t<b_t$, then
$$
 m\le c_{t+1}-b_t\sum_{i=1}^{s-1}(a_t/b_t)^i.                       \tag{2}
$$
Indeed the law reweighted by $X^t(1-P)$ has total mass $c_t-c_{t+1}$ and unnormalized first moment at least $a_t$. Apply Jensen to each power of $P$, and use that $a^i/b^{i-1}$ decreases in $b$. No simultaneous hard-atom optimizer is used.

The routine **prep** certifies $d_t$ at $1\le t\le10$. Each price row gives a polynomial $p$ and a nonnegative number $z$ in units of $10^{-10}$, after adding 39990 units to the constant term. We check
$$
 p(x)\ge0,\quad p(x)\ge(x^t-z)x(1-x)\qquad (0\le x\le1)
$$
by interval Bernstein subdivision. Since the conditional variance lies between zero and $x(1-x)$, we may take $d_t=E p(X)+.04774 z$ rounded upwards: $EP^2-c_2\le.04774$. For larger $t$ simply use $m\le c_{t+1}$.

For $t=0$ we use more than the one-dimensional mean. At a stationary posterior there is a coupling $(u,v)$ with both marginals that of $P$ and $u+v\le1$. Indeed take the two orientations $(1-A)B/W,(1-B)A/W$ under the same output tilt $W/w$; $W=0$ has zero tilted mass. For $k\ge3$ and $0<r<1/2$ define
$$
 D(x)=\sum_{i=0}^{k-2}(i+1)r^i x^{k-2-i},\qquad
 C=\frac{r^2D(0)+(1-r)^2D(1)}{r^2+(1-r)^2},\qquad
 H(x)=x^k+(x-r)^2(C-D(x)).
$$
Then $H$ is quadratic, say $A_0+B_0 x+Cx^2$, with $B_0=kr^{k-1}-2Cr$. On the triangle,
$$
                         u^k+v^k\le H(u)+H(v).                     \tag{3}
$$
At fixed sum the left side is convex in $(u-v)^2$ by the even binomial expansion, while the right side is affine. At the equal endpoint, $D(u)\le D(1/2)\le C$ by monotonicity, convexity and the weights defining $C$. At the other endpoint one argument is zero. The negative part of $H(x)-x^k$ is nondecreasing (it vanishes through $1/2$) and at $1$ it exactly equals $H(0)$. This proves (3). In particular the three configurations $(1,0),(0,1),(r,r)$ are simultaneous contacts; if their mixture realizes prescribed first two moments, it is extremal for the relaxed coupling problem.

Taking $r=.35758$, the checker uses $B_0<0$, $C>0$, and the moment bounds to verify
$$
                 EP^k\le .2515+.4972\cdot .3576^k\qquad(k\ge3).
$$
It checks $3\le k\le80$ rationally, and $EP^{80}<.2515$ suffices after that.

## 2. Count comparison through infinity

Use XI (1) at $k=-.4$ with $a=.145981,\ b=.356127$. Indeed, with $F(k)=\int_0^1 e^{ku}du$ and $G(k)=\int_0^1(1-u)e^{ku}du$, the tangent coefficients $G-G'F/F'$ and $G'/F'$ are respectively in $(.1459808,.145981)$ and $(.3561265,.356127)$ by integrating the alternating exponential polynomials of degrees 12 and 13. Rounding both up preserves the inequality.

For the weights in XI (8)–(9) use
$$
 \ell_{2,N}=\sum_{(b,w)\in\text{atoms}}\frac{w}{10^8}
                         \left(\frac{b}{1000}\right)^{N-2},
\qquad
 \ell_{3,N}=.069+.109\cdot.94^{N-3}+.062\cdot.52^{N-3}.
$$
Thus the listed masses already include the square or cube of the atom location as appropriate.

In XI (4), $w(m,n)=a(m+n)^2/[(4/3-2b)m+(2/3-2b)n]$ is convex in $m$ and increasing in $n$ on $m\ge n$. With upper bounds $\bar m,\bar n$ from §1 and the scalar table (linear interpolation is upwards by convexity), enlarge $\bar m$ to at least $\bar n$. Then
$$
                    W_s=\max(w(\bar m,\bar n),w(\bar n,\bar n))
$$
is valid even if $m<\bar n$, by first increasing $n$ up to $m$ in that case. The routine **harmonic** checks count two directly, and for $3\le N\le1200$ checks $W_s<\ell_3$ and
$$
              \sum_{s=2}^N s(s-1)\frac{W_s-\ell_2}{\ell_3-W_s}<0 .
$$
It uses fixed-point arithmetic with unit $10^{-10}$, rounding matrix weights $W_s$ upwards, both moment sequences $\ell_i$ downwards, and each signed ratio upwards. For the latter comparison, if $\ell_2\ge\ell_3$ at the rounded values the diagonal comparison follows directly; otherwise the summands increase in $W_s$. A stronger diagonal comparison for lower moments suffices by the projection formula at the end of XI. In (2) the subtracted sum is computed downwards by $Z\gets a_t+(a_t/b_t)Z$ once per increment in $s$.

For $N>1200$, $n<.0001$ by row 1114. Convexity in $n$ by the same quadratic-over-linear rule gives
$$
                    w(m,n)\le .236 m+.79 n
$$
by checking $n=0,m$. One may take $W_s=.236 M_t+.000079$, $M_0=.2516$ and $M_t=c_{t+1}$ for $t\ge1$. Thus $W_s<.0635$ for $t=0,1$ and $W_s<.0455$ thereafter. Since $\ell_3\ge .069$, the factor $(1-W_s/\ell_3)^{-1}$ is below 13 on the first two and below 3 on the rest. The normalized plain weights $\eta_s$ in XI are at most $3/N$, and $\sum_{t\ge0} c_{t+1}\le4$. Thus the weighted quotient in XI (9), by ignoring the denominator which is at least one, is bounded above by
$$
     \frac{6\cdot13\cdot.0635}{N}+3\left(\frac{3\cdot.236\cdot4}{N}+.000079\right)
             <.014 <\ell_{2,N},
$$
using the atom at one. This disposes of every count, without a spectral truncation.

## 3. Two one-variable Schur majorants

For the two tests of XI (8) take
$$
 P_2(q)=1-.602q+.215q^2,\quad P_3(q)=.25+1.16q-.52q^2+.11q^3,\qquad
 h_j(p)=P_j(1-p)/(1-p)^{i_j},\quad(i_2,i_3)=(1,3).
$$
Both are positive and bounded below; scale up by four if needed. For $0\le y<1$ let
$$
 q=1-y,\quad d=1-yV,\quad z=(1-V)/d,\quad r=(1-U)/V,\quad
 u=q(1-U)/d=r(1-z).
$$
Here $U,V$ are the scalar two-list probabilities of XI, with $U+V\le1$; use the continuous formula for $u$ at $V=0$. Put
$$
 F_j(y)=q^{i_j} E\sum_\pm |g'_\pm(y)|^j h_j(g_\pm(y)).
$$
Directly,
$$
 \begin{aligned}
 F_2(y)&=E\left[\frac{(1-U)z^2}{d}P_2(u)
                      +\frac{q V^2(1-V)}{d^3}P_2(z)\right],\\
 F_3(y)&=E\left[z^3P_3(u)+(1-z)^3P_3(z)\right].                     \tag{4}
 \end{aligned}
$$

**Order two.** $F_2$ is convex. For $V>0$ its integrand is $V/(1-V)$ times
$f(z)=r z^3P_2(r(1-z))+(1-z)z^2P_2(z)$. As $z'=Vz^2/(1-V)$, it suffices to show $2f'+zf''\ge0$. The first term contributes at least $12\cdot.613 z^2$ since $r\ge1$ and $P_2$ is decreasing and convex. The second contributes $6z-19.224z^2+16.34z^3-6.45z^4$. Their sum is positive for $z>0$ by $6-11.868z+9.89z^2>0$. The case $V=0$ follows by continuity. The integrand is bounded by $(1-U)/(1-V)$: use $P_2\le1$ and $r z^3+(1-z)z^2\le r$. Thus $F_2(1)\le5$ by a limit.

The 51 rows of **Rows2** give certified upper bounds at their indicated nodes; complete them by $(1,5)$ and interpolate linearly to obtain a nondecreasing upper bound $B$. With $(x_i,w_i)$ the locations and adjusted masses of $\ell_2$, the routine **schur2** verifies
$$
           12.80036\sum_i w_i\frac{1-p}{1-x_i p}B(x_i p)
                        \le .9999 P_2(1-p).                         \tag{5}
$$
On a closed interval take the fraction (constant one if $x_i=1$) and right side at the left endpoint and $B$ at the right endpoint. Bisect until verified.

**Order three.** $F_3(y)/(1-y)^3$ is convex. The positive branch is a product of nonnegative increasing convex functions, using the same properties of $h_3$ and $g_+$. On the opposite branch differentiate $V^3 d^{-3}P_3(z)$ twice: the sign follows from $3+23.2 z-15.6 z^2+4.62 z^3>0$. The 39 rows of **Rows3** give $F_3\le.270$ at nodes whose consecutive $q$-ratios are at least $.8798$. On each intervening interval the chord for $F_3/q^3$ gives $F_3\le.277$: for ratio $r$ and interpolation parameter $t$ the factor is
$$
     (1-t+rt)^3(1-t+t/r^3)\le 1.025 .
$$
It decreases in $r\le1$, and at $.8798$ the maximum is checked at the endpoints and $t=(r^{-3}-1-3(1-r))/(4(1-r)(r^{-3}-1))$.

For the remaining $q\le .008$ use $P_3(x)\le.25+1.16x$ and $u=1-z+q(1-U-V)/d$ in (4). This gives
$$
 F_3\le .25+.41 E[z(1-z)]+1.16q\le .25+2.8q,
$$
since $1-z\le q V/(1-V)$. Consequently the required comparison is implied by
$$
 12.80036\cdot.277\left[.069+.109\left(\frac q{.06+.94q}\right)^3
                          +.062\left(\frac q{.48+.52q}\right)^3\right]
                 \le.9999 P_3(q).
$$
Both sides increase in $q$; **schur3** verifies it on 2000 equal intervals by opposite endpoints. This and (5) prove XI (8) with a strict gap.

## 4. How the 90 rows certify (4)

We adapt the polynomial primitives and idea of [North IV §2](../estimates/FULL-ROWS.md). A row gives the argument $y$ in millionths, the desired upper value in $10^{-7}$ units, then coefficients in $10^{-12}$ units on the following symmetric functions:
$$
 1,\quad (U^k+V^k)/2\ (1\le k\le12),\quad
 (a^i b^j+a^j b^i)/2\ (1\le j\le4,\ 0\le i\le j),
$$
where $a,b$ are independent scalar survival products. Their moments are computed from $E a^j=\exp(\lambda\sum_{k=1}^j(-1)^k\binom jk c_k^2)$ with Taylor lower/upper polynomials of orders 33 and 34. The checker pays for both coefficient signs and adjusts the constant up to the allowed expectation budget, verifying the result. It then proves the combination dominates the symmetrized integrand of (4) **pointwise**.

Specifically sort $U\ge V$ and parameterize by $s=1-U+V,\ x=V/(1-U)$ in the unit square. Put $M=1+x,\ L=1+x-sx$. Then $(U,V)=(1+x-s,sx)/M$, $(a,b)=(s(1-x)/L,1-x)$. For an individual term $A_k(1-p)^{k-j}$ of $h_j$ with $0\le k\le3$, the unsymmetrized integrand is
$$
 A_k\frac{q^{k+i_j-j}(1-U)^k(1-V)^j+q^{i_j} V^j(1-V)^k}
             {(1-yV)^{j+k}} .
$$
The checker clears both orientations to power $j+3$, the moment basis by $M^{12}L^4$, and all decimal factors. Conversion to a bivariate Bernstein array uses $x^k=\sum_{i\ge k}\binom ik \binom nk^{-1} B_{i,n}(x)$ with denominators cleared. Subdivide alternately along either axis by de Casteljau at one half, rounding averages down, until each coefficient is nonnegative. This gives a pointwise lower bound of zero. No empirical grid is an assumption.

Replay: count comparison passed, 333 one-variable leaves in (5), order-three comparison passed. The 51 and 39 pointwise checks respectively consumed 1422 and 366 bivariate leaves, maximum depths 13 and 9. Combining §§1–4 with XI proves (1).

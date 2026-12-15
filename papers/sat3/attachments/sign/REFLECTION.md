# Two independent half-stars give the sign comparisons

Here is a real-variable route to the two inequalities used in [the sign argument](CHANNEL-CORE.md). The starting point is the distinction between changing a **site law** and changing a **pair law**. To locate a maximum, [the posterior Gram argument](../../../shared/posterior-gram.md) varies a site law. To compare the value there with an endpoint, we now interpolate whole pair laws. A midpoint on that segment can be sampled by combining two independent half-stars. This gives a positive kernel in the interpolation parameters.

The low and intermediate comparisons need only a two-by-two Gram inequality and a chord. For the correction at the fully revealing endpoint we give a finite matrix argument. Neither argument uses a Mellin transform. The sign estimates on the actual kernels and the numerical work in [the main paper](../../README.md) are still needed.

## 1. Reflection of two halves

A warning carries survival $1-Z$ and prior survival $1-z$, with $E[Z\mid z]=z$, $0\le Z\le1$, $z<1$ and $E(1-z)^{-1}<\infty$. The two endpoints have the same prior. For a law on the segment indexed by $t\in[0,1]$, take independent Poisson lists of mean $\lambda$ on both sides. Write $J(t)$ for the expected site entropy $\ell(W/w)$, with $\ell(r)=r\log r$, $W$ the posterior compatibility and $w$ the prior one. Use zero at zero. Write $D$ for a signed difference of calibrated warning laws with the same prior, oriented consistently throughout a derivative. Several different marked directions may be used, each with its own common prior.

A half-star uses means $\lambda/2$. Multiply its arm survivals by one extra signed mark in direction $D$ on a uniformly chosen side. Denote the signed law on the resulting two arm pairs by $D_t$. For two half-star states use posterior survivals $(a,b),(c,d)$ and corresponding prior survivals with subscript zero. Reverse the sides in the second half and set
$$
 U=ad+bc-abcd,\qquad U_0=a_0d_0+b_0c_0-a_0b_0c_0d_0,\qquad
 L(x,y)=\ell(U/U_0).
$$
The reversal preserves the law, including the uniformly placed mark. If $H_{ij}(t)$ denotes the twice-marked derivative of $J$ in directions $D_i,D_j$, then
$$
 H_{ij}((s+t)/2)=(2\lambda)^2\int L(x,y)\,D_{i,s}(dx)D_{j,t}(dy).       \tag{1}
$$
In particular, $H_{11}=J''$ if the first direction is the change along the segment. Indeed the merged lists have mean $\lambda$ and midpoint law. In differentiating at a fixed list length, pick the two distinct ordered positions. Decreasing the corresponding Poisson counts leaves precisely the two independent insertions. Each mark has two choices of side. These differentiations through order two are continuous up to the endpoints. Conditional on the prior list, $E(U/U_0)=1$ and $0\le U/U_0\le1/U_0$, so the absolute entropy has conditional mean at most $-\log U_0+2/e$. The inverse moment bound makes its list average at most linear in the list length, even after either insertion. Polynomial factors from differentiating are harmless under the Poisson law.

**Positivity.** For any finite family of signed half-stars, the matrix of the pairings on the right of (1) is positive semidefinite. Conditional on all priors, each signed half annihilates $1,a,b,ab$. This follows by conditioning also on the side of the mark and on all old reports. Only one survival is multiplied by the fresh variable, whose signed mass and first moment vanish. To use different prior distributions one can always integrate over two independent prior lists after this cancellation.

Put $T=(a-b)/(a+b)$ and $R=ab/(a+b)$, using zero for both when $a+b=0$. Write $S=TT'+2RR'$ with primes referring to the second state. Then
$$
 U=C(1-S),\qquad C=(a+b)(c+d)/2.
$$
Since $T^2+2R^2\le1$, we have $|S|\le1$. The same factorization holds at the prior, where $|S_0|<1$. In $\ell(U/U_0)$ the term $(U/U_0)\log(C/U_0)$ vanishes in the signed pairing. The log of $C$ splits into two single-state terms and each is annihilated by the opposite signed mark. The log of $U_0$ is fixed by the priors. Products involving a zero posterior sum are interpreted by continuity. The term linear in $S$ also disappears since $CS=C-U$. What remains is
$$
 \frac{C}{C_0}\sum_{l\ge2,\ j\ge0}\frac{S^l S_0^j}{l(l-1)} .          \tag{2}
$$
Here $C/C_0$ is a product of one-state factors. Each term is an ordinary tensor Gram. For the reciprocal expansion use $|S_0|$ in the majorant. When $S_0\ge0$ the majorant is $C/U_0$. When $S_0<0$, the denominator $C_0(1+S_0)$ is $a_0c_0+b_0d_0+a_0b_0c_0d_0$, again at least a product of independent positive prior arms. Each inverse arm has finite mean by Poisson multiplication. Also $C|\log C|$ is bounded, and the term involving $\log U_0$ is integrable by calibration before subtraction. This proves positivity and justifies the exchanges even when some posterior survivals vanish.

## 2. A chord in place of a spectral integral

Let $H=J''$ along the given segment. For every real $k$ the function $h(t)=e^{-kt}H(t)$ is convex. Indeed (1) gives a positive midpoint Gram. Multiplying its row and column at $s$ by $e^{-ks/2}$ preserves positivity. Testing against $(1,-1)$ gives midpoint convexity, and continuity finishes the argument.

Put
$$
 F(k)=\int_0^1e^{kt}\,dt,\quad G(k)=\int_0^1(1-t)e^{kt}\,dt,\quad
 b=G'(k)/F'(k),\quad r=1-b,\quad a=G(k)-bF(k).
$$
Here $r\in(0,1)$ is a weighted mean. On $[0,r]$ the chord through $0,r$ lies above $h$. On $[r,1]$ its continuation lies below. Multiply by $(r-t)e^{kt}$ and integrate. The slope term vanishes since $\int_0^1(r-t)t e^{kt}\,dt=0$. The constant term gives $aH(0)$. Thus
$$
 J(1)-J(0)-J'(0)\le aJ''(0)+b(J'(1)-J'(0)).                        \tag{3}
$$

The passage from the two-by-two Gram condition through the weighted chord to (3) is formalized in [Chord](../../../../lean/lean-4.34.1/Response/SAT/Chord.lean) and [Tangent](../../../../lean/lean-4.34.1/Response/SAT/Tangent.lean). The latter takes the vanishing first moment as an input. [The Poisson comparison](../../../../lean/lean-4.34.1/Response/SAT/RealGram.lean) supplies the derivative and midpoint hypotheses for the actual site fee. It starts with two calibrated warning laws. [Two marks](../../../../lean/lean-4.34.1/Response/SAT/Insert.lean) differentiate the series, [reflection](../../../../lean/lean-4.34.1/Response/SAT/Switch.lean) swaps the second pair of arms, [calibration](../../../../lean/lean-4.34.1/Response/SAT/Remove.lean) removes the one-sided terms, and [the four placements](../../../../lean/lean-4.34.1/Response/SAT/Orient.lean) identify the second derivative with the marked Gram. [Averaging](../../../../lean/lean-4.34.1/Response/SAT/Family.lean) uses independent samples and only requires integrability under the product law. In particular no diagonal moment or spectral representation is required.

## 3. Read the marks in real coordinates

Use the weighted array inner product and notation of [the channel argument, §1](CHANNEL-CORE.md). Identify a direction with its differences of moments $E Z^s z^t$, in the order new minus old, $s\ge2,t\ge0$. This convention is opposite to a difference of deficits. These arrays are square summable since each moment is at most $E z^{t+1}$. If $q$ is the updated array of moments under the tilt $W/w$, the first and second marks satisfy
$$
 J_i'=2\lambda\langle q,D_i\rangle,\qquad
 H_{ij}=2\lambda^2\langle D_i,K D_j\rangle,\qquad 0\preceq K\preceq I. \tag{4}
$$
For the first identity an extra warning multiplies the old likelihood by $(1-Zv)/(1-zV)$, where $v,V$ are the posterior and prior probabilities of the excluded state in the old star. The term in the old log vanishes by calibration. Expand $(1-Zv)\log(1-Zv)$, cancel the linear and denominator-log terms, and expand $1/(1-zV)$. Independence gives the pairing. The old star is symmetric under interchanging its arms. All the series with positive coefficients before differencing are bounded in expectation by the inverse prior survival of the mark.

**A complete update increases the score.** Let $\nu$ be any calibrated channel, $m$ its array and $q$ the array of $\mathscr T\nu$. Interpolate the pair law of $\nu$ with that of $\mathscr T\nu$. The diagonal of (1) is nonnegative, so $J(1)-J(0)\ge J'(0)$. The first identity of (4) gives $J'(0)=2\lambda\langle q,q^2-m^2\rangle$. Subtract the change in clause entropy to obtain
$$
 \Phi(\mathscr T\nu)-\Phi(\nu)
 \ge \frac{2\lambda}3\int_\ell (q-m)^2(q+2m).
$$
The [formal proof](../../../../lean/lean-4.34.1/Response/SAT/Whole.lean) works without an information ordering between the input and its update. This also gives a second proof of stationarity at a maximizer when $\lambda>0$ and $E X^2>0$. Indeed the weights are strictly positive in every coordinate, so equality forces agreement of all mixed moments, using calibration for orders zero and one. The bound by itself makes no claim that repeated updating reaches a global maximizer.

Here is a direct proof that the second identity defines a bounded operator. Use the seminorm from (1), **without** its prefactor. At an empty half-star the squared norm of the marked law equals $\|D\|^2/2$. When the marks fall on the same side after reversal the other arm survives and the entropy is zero. Otherwise the likelihood is $(1-ZZ')/(1-zz')$ and the same series gives the inner product. This calculation extends by linearity to finite combinations.

Fix one background half-star, with posterior arms $(u,v)$ and prior arms $(u_0,v_0)$. Multiply every marked state by these same arms before pairing. The new numerator becomes $uv(ad+bc-uvabcd)$. If $uv=0$ the pairing is zero. Otherwise in (2) we pick up $uv/(u_0v_0)$ and change $2RR'$ to $2uvRR'$ and likewise at the prior. The cancellation still holds. Expanding the powers binomially shows that each coefficient in the sum of squares has decreased weakly before the common prefactor. Convergence follows by the same majorant argument with the modified coefficients. Therefore the squared norm is at most $uv/(u_0v_0)$ times its value at the empty half-star. Averaging the half-stars inside the norm costs at most the average squared norm, by (1) applied to differences of two realizations. The expected prefactor is one. This proves the claimed bound with the factor $1/2$ and shows that equal moment directions give the same pairing.

For density, fix a prior $y\in(0,1)$ and compare a binary report of mean $p$ with the constant report $p$, $0<p<1$. Use small equal masses and a common residual report to restore the prior mean $y$. After rescaling, the difference gives $(p-p^s)y^t$. A vector orthogonal to these for all $p,y$ vanishes by uniqueness of the two convergent power series, first in $y$, then in $p$. Hence the bounded symmetric form defines $K$ on the whole array space.

To compute $KD_j$, take the first identity of (4) and mark the old tilted output once, in direction $D_j$. Equivalently differentiate at zero intensity of an added Poisson type and subtract its two laws. Each output coordinate is a valid test by density, since the following marked output array belongs to the space. With the notation of [§4 there](CHANNEL-CORE.md) it is the signed average, under the old tilt and the added mark $(p,y)$, of
$$
 \sum_\pm \frac{1-pv}{1-yV}g_\pm(p)^s g_\pm^0(y)^t .
$$
Indeed the two placements give these updates by direct multiplication. For either positive law, calibration after updating bounds each summand in expectation by the corresponding prior moment of order $t+1$, summable over $t$ since the reciprocal updated complement is bounded by the reciprocal of one augmented prior arm. The two placements here are summed, accounting for the remaining factor $\lambda$. Taking the centered second difference in $p$ as in §4 there now proves its formula (6) directly. In particular this gives both [the null kernel](../planting/DISK.md) and [the moving field, (3)](TWO-POLE-BARRIER.md).

At full revelation one can check the normalization separately. Unless both old posterior arms survive, the likelihood numerator is zero or a product of one-arm factors, so the two signed marks kill its entropy after expansion of the log. When both survive, only opposite placements contribute. With old **prior** arms $a,b$ the factor for the two marks is
$$
 \frac{ab}{1-[1-a(1-z)][1-b(1-z')]} .
$$
The numerator is the conditional probability of joint survival. The posterior series gives $Z^s Z'^s/[s(s-1)]$. Expanding the displayed denominator geometrically gives the Gram of $f\mapsto E[aJ_a f]$ in the second coordinate at fixed $s$, since $J_a$ sends $z^t$ to $(1-a+az)^t$. This recovers [the full rows](../estimates/FULL-ROWS.md).

## 4. Apply the chord at no revelation

Start at the null law and end at a stationary channel. The first direction is $Y=m^2-n^2$ and the endpoint arrays $q$ are $n,m$. The change of the clause entropy equals $\int_\ell(m^3-n^3)$ by the same one-variable series. Substituting (4) in (3) gives
$$
 \frac{\Phi}{2\lambda}\le
 \lambda a\langle Y,K_NY\rangle-
 \int_\ell(m-n)^2[(1/3-b)n+(2/3-b)m].                              \tag{5}
$$
[The score comparison](../../../../lean/lean-4.34.1/Response/SAT/Scores.lean) proves this inequality with the curvature term written as $aJ''(0)/(2\lambda)$. Its theorem applies to any two stationary endpoints, replacing the left side by the score difference divided by $2\lambda$. The formal statement is multiplied through by $2\lambda$. The two penalty sums are exactly the two orders of the [clause Gram](../../../../lean/lean-4.34.1/Response/SAT/Gram.lean). Identifying and bounding the curvature by the numerical kernels is a separate step.

This is the tangent estimate used in the low and middle bands. Only the two endpoint updates need to be stationary.

## 5. The full endpoint by a finite matrix argument

We need one stronger consequence of (1). Suppose $\theta,\eta,r_*>0$ and
$$
 a+bF(x)-G(x)\ \ge\ r_* F(x)^2/(\theta+\eta e^x)
 \qquad (x\in\mathbb R).
$$
For any two directions with the first along the segment, and any real $s$, we claim
$$
 \int_0^1(1-t)H_{11}(t)\,dt
 \le aH_{11}(0)+b\int_0^1 H_{11}
     -2s\int_0^1 H_{12}
     +\frac{s^2}{r_*}[\theta H_{22}(0)+\eta H_{22}(1)].               \tag{6}
$$

Take an integer $n>0$, set $H_j=H(j/n)$, and factor the single positive block matrix
$$
 [H((i+j)/(2n))]_{0\le i,j\le n}=[V_i^* V_j]_{0\le i,j\le n}
$$
using (1), with two columns per $V_i$. On the span of the columns with $i<n$, let $P$ denote orthogonal projection onto that span and send $V_i$ to $PV_{i+1}$. This is well-defined because a relation among the columns remains zero after shifting and pairing against each earlier column, by the Hankel identity. The same identity gives symmetry. Use an orthonormal eigenbasis $e_l$ with real eigenvalues $r_l$. Then
$$
 e_l^*V_j=r_l^j e_l^*V_0\quad(0\le j\le n).
$$
We only need equal-time pairings. Squaring the eigenvalues takes care of their signs. Put $q_l=r_l^2$ and $B_l=V_0^*e_le_l^*V_0$. This gives
$$
 H_j=\sum_l q_l^j B_l\quad (j<n),\qquad H_n=\sum_l q_l^n B_l+E,\quad E\succeq0 .
$$
The extra term is the Gram of $(I-P)V_n$. [The finite mesh theorem](../../../../lean/lean-4.34.1/Response/SAT/Hankel.lean) implements this construction using the finite spectral theorem once. It requires no invertibility of a moment matrix. It retains only the diagonal bounds on the last remainder, which suffice below.

Drop the zero eigenvalues. For every other index put $x_l=n\log q_l$ and form $P_n(t)=\sum_l e^{t x_l}B_l$. It agrees with $H$ at all interior grid points. At both endpoints its diagonal entries are bounded above by the corresponding entries of $H$. For one exponential use the scalar inequality at $x_l$ in matrix form with diagonal entries $a+bF-G,s^2(\theta+\eta e^{x_l})/r_*$ and off-diagonal $-sF$. Pair this positive matrix by trace with $B_l$ and sum. This proves (6) for $P_n$, and the endpoint terms on its right can only increase when replaced by those of $H$.

To see why the integrals converge, each entry of $P_n$ is bounded on $[0,1]$ in absolute value by the sum of the two endpoint traces of $H$, using $e^{tx}\le1+e^x$ and positivity of $B_l$. On $[\delta,1-\delta]$ the same sum divided by $\delta$ is a common Lipschitz bound, since $|x| e^{tx}\le(1+e^x)/\delta$ there. Thus for each interior $t$ one can compare to $\lfloor nt\rfloor/n$ and use continuity of $H$. Dominated convergence gives (6). The [formal argument](../../../../lean/lean-4.34.1/Response/SAT/Matrix.lean) proves this for any two indices of a continuous finite matrix function satisfying the midpoint Gram condition.

For the segment from full revelation to the stationary channel put $d=c-m$, $R=c^2-m^2$ and $h=cd$. Use $D_1=-R$ and $D_2=-h$. The second direction compares a warning with one fully revealing sibling and one target report to a fully revealing warning. The first-mark identity at both endpoints gives
$$
 \int_0^1 H_{11}=2\lambda\langle d,R\rangle,\qquad
 \int_0^1 H_{12}=2\lambda\langle d,h\rangle .
$$
Write $C$ for multiplication by $c$. Suppose $2\lambda C^{1/2}K C^{1/2}$ is bounded above by $q_* I$ at the start and $QI$ at the end, with $q_*>0$ and $\theta q_*+\eta Q\le q_*$. Then (4) gives
$$
 H_{11}(0)\le\lambda q_*\int_\ell R^2/c,\qquad
 \theta H_{22}(0)+\eta H_{22}(1)\le\lambda q_*\int_\ell cd^2 .
$$
Take $a\ge0$ and $s=2r_*/q_*$. Add $J'(0)=-2\lambda\langle c,R\rangle$ and the clause difference $(4\lambda/3)\int_\ell(c^3-m^3)$ to (6). With $y=2-d/c$ this proves
$$
 \frac{\Phi-F_0}{\lambda}
 \le\int_\ell cd^2\,[a q_* y^2+2by-4r_*/q_*-2+(4/3)(2-y)].
$$
The [two-mark Gram](../../../../lean/lean-4.34.1/Response/SAT/Blocks.lean), [integration of the derivatives](../../../../lean/lean-4.34.1/Response/SAT/Integrated.lean) and [stationary improvement](../../../../lean/lean-4.34.1/Response/SAT/Improved.lean) are formalized. The last theorem uses the scalar price and the weighted bound on $H_{22}$ as inputs. It leaves $aH_{11}(0)$ on the right so that the estimate at full revelation can be supplied separately.

This is exactly the input to [the shape estimate](MOVING-FRAME.md) and [the two-pole bound](TWO-POLE-BARRIER.md). In particular the matrix argument applies with the rational constants in §5 of the latter. It uses no estimate on the norm of the operator between the two endpoints.


## 6. The scalar price with two rational cuts

[The price theorem](../../../../lean/lean-4.34.1/Response/SAT/Priced.lean) supplies the scalar input of §5 with
$$
 (a,b,r_*,\theta,\eta)=(.066910,.570841,.118672,.75,.115608).
$$
For $x\ne0$ multiply by $x^2(\theta+\eta e^x)$ and use $xF(x)=e^x-1$ and $xG(x)=F(x)-1$. At zero use $F(0)=1,G(0)=1/2$. The remaining inequality is $D(x)\ge0$, with
$$
 D(x)=[a x^2+b x(e^x-1)-(e^x-1-x)](\theta+\eta e^x)-r_*(e^x-1)^2 .
$$
For $u\ge0$ use $10^{12}D(u)$ and $10^{12}e^{2u}D(-u)$. Each is a sum of three terms $P(u)e^{ju}$ for $j=0,1,2$ and quadratic $P$. The [derivative rule](../../../../lean/lean-4.34.1/Response/SAT/Jet.lean) replaces $P$ by $P'+jP$. The twelfth derivative is nonnegative in both cases, using $e^u\le e^{2u}$ to absorb the negative constant and linear terms in the second case. Thus the Taylor sum through degree eleven is a lower bound.

After extracting $u^2/11!$, the remaining polynomial has degree nine. Use the cut $c=161/200$ on the [positive side](../../../../lean/lean-4.34.1/Response/SAT/Plus.lean) and $c=11871/10000$ on the [negative side](../../../../lean/lean-4.34.1/Response/SAT/Minus.lean). On $[0,c]$ expand in $u^i(c-u)^{9-i}$ and on $[c,\infty)$ expand in $(u-c)^i$. All coefficients in these four identities are positive rationals. Lean checks the identities directly, so the search for the cuts need not be trusted.


## 7. A discrete crossing and a uniform bound

For the deficit inequality in [Moving Frame §2](MOVING-FRAME.md) we can avoid interpolation in the index, interval subdivision and a separate limit estimate. Write $c=c_{t+1}=E X^{t+1}$ and $D_n=1-E(P^{n+1}X^t)/c$ for $n\ge1$. Let $g(y)=y^3(.83-y)$ and $\tau=.6225$. We need
$$
 \sum_{n\ge1}\frac{g(D_n)}{n(n+1)}\ge0 .
$$
Here $P$ is the posterior and $X$ the prior. If $EP^2\ge .368$, then $D_1\le .23$. For $t=0,1$ use $E[P(1-P)X^t]\le c_1-.368$ and $c_1\ge c_2$. For $t=k+2$ use $E(P^2X^t)\ge c_{t+2}$ by calibration and
$$
 c_{k+4}-.77c_{k+3}\ge .77^k(c_4-.77c_3),
$$
since $X^3(X^k-.77^k)(X-.77)\ge0$. This only needs $c_1\le .4292,c_2\ge .2672,c_3\le .1919,c_4\ge .1483$.

If the nondecreasing sequence $D_n$ stays below $\tau$, each summand is nonnegative. Otherwise take the **first integer** $m$ with $D_m\ge\tau$. For each $p>0$ the secants
$$
 \frac{(1-D_n)/p^n-1}{n}
$$
are nondecreasing. Indeed they are averages of $(z^n-1)/n$ with $z=P/p$ under bias $PX^t/c$. After clearing denominators the adjacent difference has numerator $nz^{n+1}-(n+1)z^n+1$. It starts at $(z-1)^2$ and increases by $(n+1)z^n(z-1)^2$. At $p=.77$ the first secant is nonnegative. Thus $p^m=1-D_m$ has a solution in $[.77,1)$. For this $p$ the secant at $m$ vanishes. Before $m$ we have $1-p^n\le D_n<\tau$, and from $m$ on we have $1-p^n\ge D_n\ge\tau$. Since $g$ increases and then decreases at $\tau$, the geometric deficits give a lower bound term by term.

Put $B(z)=(1-z)\log(1-z)/z$. By the [entropy series](../../../../lean/lean-4.34.1/Response/Observation/Series.lean), $\sum_{n\ge1} z^n/(n(n+1))=1+B(z)$. Thus the geometric sum is
$$
 L(p)=1.51 B(p)-3.51 B(p^2)+3.17 B(p^3)-B(p^4).
$$
Set $u=1-p$. Splitting off $\log u$ gives
$$
 \begin{aligned}
 p^4 L(p)/u={}&-u^2(1-.17p)\log u-3.51p^2(1+p)\log(1+p)\\
 &+3.17p(1+p+p^2)\log(1+p+p^2)\\
 &-(1+p)(1+p^2)\log((1+p)(1+p^2)).
 \end{aligned}
$$
Use $-\log u\ge1.38629+1-4u$. For the other three terms extract factors $2,3,4$ respectively and apply
$$
 T(z)\le-\log(1-z)\le T(z)+4z^5/15,\qquad
 T(z)=z+z^2/2+z^3/3+z^4/4
$$
at $z=u/2,u-u^2/3,u-u^2/2$, all in $[0,1/4]$. The [inequalities](../../../../lean/lean-4.34.1/Response/SAT/Log.lean) follow by differentiation. Use $\log 2\le .69315,\log 3\ge 1.09861$. The resulting [lower polynomial](../../../../lean/lean-4.34.1/Response/SAT/Resid.lean) is a positive linear combination of $x^j$ for $j=0,1,3,7,\ldots,13$ and $x^j u$ for $j=1,3,4,5$, with $x=p-.77$. This proves [the geometric bound](../../../../lean/lean-4.34.1/Response/SAT/Geo.lean) uniformly up to the open endpoint. The [crossing](../../../../lean/lean-4.34.1/Response/SAT/Crossing.lean), [secants](../../../../lean/lean-4.34.1/Response/SAT/Secants.lean) and [four moment test](../../../../lean/lean-4.34.1/Response/SAT/Four.lean) then give the result for actual calibrated laws. The Lean index starts at zero and represents $n-1$.


For the application let $\mu$ be the fully revealing channel, $\nu$ a stationary target, $G=\mathrm{gap}(\mu,\nu)$ and $H=\mathrm{gap}(\nu,\mu)$, so $0\le H\le G$. The pointwise identity
$$
 c^3g(1-m/c)=.83c(c-m)^2+3.17m(c-m)^2-(c^2-m^2)^2/c
$$
gives [the summed estimate](../../../../lean/lean-4.34.1/Response/SAT/PairWt.lean)
$\int_\ell R^2/c\le .83G+3.17H$.
With $q_*=.9036$ and $Q=1.954$ the price in §6 satisfies $\theta q_*+\eta Q\le q_*$. If the three bounds
$$
 H_{11}(0)\le \lambda q_*\int_\ell R^2/c,\qquad
 H_{22}(0)\le \lambda q_*G,\qquad H_{22}(1)\le \lambda Q G
$$
hold, [the stationary score comparison](../../../../lean/lean-4.34.1/Response/SAT/Reveal.lean) gives
$$
 \Phi(\nu)-\Phi(\mu)\le -.00012\,\lambda G .
$$
Indeed, the bound is linear in $G,H$, with the prices at $H=0$ and $H=G$ both strictly below $-.00012$ per unit of $\lambda G$. This uses the same hypotheses as the stated $-.00005$ bound with extra slack. The three displayed field bounds are separate inputs. At a scalar zero [the endpoint calculation](../../../../lean/lean-4.34.1/Response/SAT/AtZero.lean) supplies $\Phi(\mu)=0$. Indeed at full revelation each compatibility $v$ is binary. For prior compatibility $u$, the identity $\ell(v/u)=v(-\log u/u)$ allows the posterior factor to be averaged by calibration. This leaves $-\log u$ in both the vertex and clause terms, exactly the two [logarithmic costs](../../../../lean/lean-4.34.1/Response/SATModel/LogSeries.lean) of the scalar trial. At no revelation the likelihood is one almost surely. Both [endpoint laws](../../../../lean/lean-4.34.1/Response/SAT/Endpoint.lean) are [fixed by updating](../../../../lean/lean-4.34.1/Response/SAT/FixedEnd.lean) under scalar stationarity and regularity.

[One row test](BARRIER.md) gives a finite convexity argument for passing from a pointwise positive field bound at the moving endpoint to the associated quadratic bound.

# A real two-probe certificate for the scalar branch

This supplement replaces the external scalar selection input **for the proof
of the threshold**. The characterization by the orbit from the half atom is
discussed separately below. The estimates use only real kernels and a short
list of geometric atoms. They do not involve Gamma functions, frequency
cutoffs or quadrature. This is a mathematical proof with a separate integer
check, not a claim that this whole supplement has passed through Lean.

## 1. Statement and metric

Set $d=3\alpha/2$ and let
$$
 I=[4.2667842939638,4.2667842940245].
$$
The 72 moment intervals in [the check](real-grid.py), called `raw` there,
and the cap $E(1-X)^{-1}\le5$ define a class $\mathcal C$ of laws on
$[0,1)$. Coordinates are **ordinary** moments, $x_j=EX^j$, $j\ge1$.
Use
$$
 \langle v,w\rangle=\sum_{j\ge1}v_jw_j/j,\qquad
 e(p)=(p^j)_{j\ge1},\qquad \|v\|^2=\langle v,v\rangle .
$$
Powers of vectors are pointwise. For a warning hit law $Z\in[0,1)$ use
$y_j=E Z^j$. Assume $E(1-Z)^{-1}<\infty$. Form independent arms
$A,D$ by multiplying $1-Z$ for independent lists of Poisson length $d$.
Put
$$
 W(A,D)=A+D-AD,\quad V_d(y)=E[-\log W(A,D)],\quad
 T_d(y)=E e\big((1-A)D/W(A,D)\big).
$$
The notation $T$ also denotes the output law. At prior $x$ take
$Z=XX'$ with independent inputs, giving
$$
 S_d(x)=T_d(x^2),\qquad
 \Gamma_d(x)=V_d(x^2)-\tfrac{4d}3\langle x,x^2\rangle .
$$

**Claim.** For every $\alpha\in I$, there is exactly one fixed law
$x_\alpha$ of $S_d$ in $\mathcal C$. It is a continuous family, and
$\Gamma_d(x_\alpha)$ is strictly increasing with a unique zero in the
interior of $I$. The selected law at the zero meets the 72 bounds and
inverse cap for the subsequent graph and sign estimates.

For clarity, only existence of a regular nonzero stationary zero in the
box is required here. No assertion that the whole of $\mathcal C$ is
invariant is needed. Contraction on *pairs from* the box implies that
**if** an orbit eventually stays in the box, it converges to this same
law. Applying the separate half-atom orbit inclusion recovers the
half-initialization characterization. That inclusion is not used in the
proof below.

**Interface to the threshold proof.** The 72 triples are precisely
the ordered list **orbitRows** in
[OrbitData.lean](../../../../lean/lean-4.34.1/Response/SATSign/OrbitData.lean). The inward
rounding at denominator $2^{108}$ used in **orbitLimits** removes less
than $2^{-108}$ at each endpoint; (7) and §5 leave more than
$7\cdot10^{-9}\sqrt j$ on both sides at the true fixed point. The
density interval above is strictly inside that file's padded bracket.
Thus the regularity, inverse moment, supported moments, scalar recursion
and zero score are available simultaneously. In particular:

* The endogeny step needed by the reverse-report proof is the
  conditional-variance bound with **stationary** iid boundary law.
  On a tree of depth $k$ the squared difference of one leaf map is
  $(x-y)^2|f'(x)f'(y)|$ by fractional linearity. Resampling and
  Cauchy–Schwarz bound the average conditional variance by half the
  expected sum of squared derivatives. The squared-derivative test
  with weight $1/(1-x)$ gives at most $5(.974)^k/2$. This step needs
  the stationary recursion and moment estimates, not convergence from
  a deterministic boundary. The marked soft extension uses the
  ten-row positive-kernel test on the same scalar inputs.
* On the channel side, stationarity of the input identifies both
  endpoint channels and the zero score identifies their values.
  The sign checks use the moment and inverse bounds with the displayed
  interval for the rate. No choice among fixed laws outside this box,
  or dynamical information about how the input law was found, enters
  the sign checks. The upper comparison uses the very same fixed law,
  not an independently chosen approximating law.

## 2. The response and the loose majorant

**Query and response.** Query whether each sign of a partial star has
survived without a warning, keeping the two independent input sources.
The forced cases and the free case have retained masses
$$
  x(a,b)=(a(1-b),(1-a)b,ab)^\top,\qquad {\bf1}^\top x=W(a,b).
$$
The second normalized mass is the actual output probability. A new
pair of survival factors $(u,v)$ acts on the **raw** record by
$$
 M_{u,v}=
 \begin{pmatrix}u&0&u(1-v)\\0&v&v(1-u)\\0&0&uv\end{pmatrix},
 \qquad M_{u,v}x(a,b)=x(ua,vb).
$$
These are Query–Response Systems in the precise finite-table sense:
[Record.lean](../../../../lean/lean-4.34.1/Response/SATModel/Record.lean) proves both
merge laws and the equalities with the actual normalized site.
The merge laws alone do not imply nonexpansion.

Pair records across opposite signs using
$H=\left(\begin{smallmatrix}0&1&1\\1&0&1\\1&1&1\end{smallmatrix}\right)$.
Then $M_{u,v}^{\top}H=HM_{v,u}$. For $0<a,b,c,f\le1$ write
$$
 C_r((a,b),(c,f))=-\log(af+bc-rabcf),\qquad
 C_1=-\log(x(a,b)^\top H x(c,f)).
$$
On total-mass-zero signed lists, $C_r$ is positive semidefinite
for $0\le r\le1$ by the [real chart test](../../../../lean/lean-4.34.1/Response/QRS/Gram/Chart.lean).
Indeed, putting $T=(a-b)/(a+b)$, $R=ab/(a+b)$ gives, up to
one-argument terms, $-\log(1-TT'-2rRR')$. The logarithmic series
has nonnegative Gram coefficients at every power of $r$.

Use $C_1$ for the norm, quotient null vectors and complete. Multiplying
every record by the same pair of survival factors $u,v>0$ changes
$C_1$ to $C_{uv}-\log(uv)$. The constant vanishes on centered tests.
In the chart above the contrast $T$ stays fixed and $\sqrt2R$ is
replaced by $\sqrt{2uv}R$. The difference of the two dot products is
$2(1-uv)RR'$, the Gram matrix of one discarded coordinate. Hence the
[projection lemma](../../../../lean/lean-4.34.1/Response/QRS/Gram/Projection.lean)
gives contraction of $S_{u,v}$ directly.
[Gram.lean](../../../../lean/lean-4.34.1/Response/SATModel/Gram.lean) implements this
on the exact positive support, including $a=1$ or $b=1$. The same
expansion will give a quantitative bound below. Independent averaging is
[Convolution.lean](../../../../lean/lean-4.34.1/Response/SATModel/Convolution.lean).
The point differences are continuous Hilbert-valued maps
on the positive square, separably valued, and norms for differences
from $(1,1)$ are bounded by a constant times
$1+\sqrt{-\log a}+\sqrt{-\log b}$. Every expectation below is finite.

Denote point masses by $[a,b]$. The vectors
$$
 h_p=([1-p,1]+[1,1-p]-2[1,1])/\sqrt2
$$
satisfy $\langle h_p,h_q\rangle=-\log(1-pq)$. Identify $h_p$ with
$e(p)$ by isometry; these span densely in the moment metric by uniqueness
of power series. The one-sided vectors $[1-p,1]-[1,1]$ separately have
the same Gram matrix.

In a half field $u$ take two independent arms of rate $d/2$. Let $K$
on the moment space be the Gram operator of $h\mapsto E S_u h$ restricted
to the symmetric vectors. Thus $0\le K\le I$. For two independent half
fields $u,v$, the products $u_1v_2,u_2v_1$ are independent full arms.
Pairing $S_u h_p,S_v h_q$ and expanding shows
$$
 (K e(p))_j= E \big[U((1-p)A,D)^j+U(A,(1-p)D)^j-2U(A,D)^j\big],
 \quad U(a,b)=(1-a)b/W(a,b).                                      \tag{1}
$$
Indeed $W(A,(1-q)D)/W(A,D)=1-qU(A,D)$, and exchange of arms gives
the same average for either orientation of $q$. The two orientations of
$p$ give the two displayed positive terms.

Along the affine segment of **warning laws** from $y$ to $y'$,
Poisson differentiation gives, at the current point and
$\Delta=y'-y$,
$$
 V'=2d\langle T,\Delta\rangle,\qquad T'=dK\Delta.                    \tag{2}
$$
To verify this, differentiate conditional on the list lengths, replacing
one mark by the signed difference law, and use
$n\Pr(N=n)=d\Pr(N=n-1)$. For the cost the increment is the logarithm
just computed, and for the moments it is (1). The other inputs stay
unchanged. Conditional cost and its absolute differentiated bound grow
at most linearly and quadratically in the counts, respectively, by the
finite mean log cost. For an individual moment the count itself suffices.
The vector formula can always be integrated first on any finite list of
coordinates, using the uniform Gram bound and then taking limits. In
particular $V$ is convex on this segment. These formulas also hold with
$d y$ as the variable, adding zeros to use a common rate when necessary.

We need two estimates on $K$. First, Jensen gives the upper bound
$E\|S_u h\|^2$ for $\langle h,Kh\rangle$. The coefficients of $r^0,r^1$
in the shifted squared norm, on the moment space, have generating kernels
$$
 G_0(p,q)=-\log(1-P^2 Q^2),\qquad
 G_1(p,q)=\frac{(1-P)(1-Q)}{1-P^2Q^2},\qquad
 P=\frac p{2-p},\quad Q=\frac q{2-q},                              \tag{3}
$$
where one **centers** both arguments at zero. This follows by averaging
$T=\pm P$ and $2R=1-P$ in the real expansion. The sum of all
coefficients is the identity. With $r=u_1u_2$ we have
$E r=e^{-dy_1}$ and $E r^2=e^{-d(2y_1-y_2)}$. In all uses below
$y_1>.18,\ y_2<.073$. Hence $E r<.32$, $E r^2<.16$ by the positive
exponential series (through degree 10 suffices). Pay every degree at
least two at the latter rate. Thus
$$
 K\preceq B=.16 I+.84G_0+.16G_1\preceq I .                         \tag{4}
$$

Second, for arbitrary positive arm laws $A,A'$ with finite mean negative logarithm put
$b(A)=E e(1-A)$. With each arm used independently twice, define $T$
and, by (1), the response **on individual probes** even when the arm
is not a Poisson product. Writing $\delta=\|b(A)-b(A')\|$, we have
$$
 \|T-T'\|\le\sqrt2\,\delta,\qquad
 \|K e(p)-K' e(p)\|\le4\sqrt2\,\delta.                              \tag{5}
$$
In fact the difference between the two expected fields $E[A,D]$
(where brackets mean point masses) has norm at most $2\delta$ by
replacing each arm in turn, using the one-sided isometry and contraction.
Testing the difference against $h_q/\sqrt2$ reads $\langle e(q),T-T'\rangle$;
for (1) first apply $S_{(1-p,1)}+S_{(1,1-p)}-2I$, of norm at most four.
For arms from $y,y'$ at the same rate,
$$
 \|b(A)-b(A')\|\le d\|y-y'\|.                                       \tag{6}
$$
Condition on the common count and telescope the independent factors, each
remaining multiplication being a contraction. Neither estimate demands
operator-norm approximation of an unknown active kernel by an atomic law.


## 3. A common center for the whole density interval

Write $d_-,d_+$ for the rates at the two ends of $I$, and $d_0$ for
their midpoint. Fix $r=31/32$. Use the table **pulse** of 35 atoms: hit
$1-r^i$ with probability given in units of $10^{-18}$. Write $y^0$ for
its moment vector. At rate $d$ use
$y^d=(d_0/d)y^0$, changing the mass of the zero atom to balance (it
starts above .09). This keeps **the whole arm law** $A_0$ unchanged by
Poisson thinning. Thus also
$$
 t=T_d(y^d),\qquad V_0=V_d(y^d)
$$
do not depend on $d$. A second table, **compressed**, gives an auxiliary
survival $A_\sharp=r^i$ on 84 atoms in the same units. There is no
assumption that this second table is itself a Poisson product.

Here are the bounds used; §6 details the integer verification. Use
$[\ell_j,u_j]$ for the stored intervals (units $10^{-10}$ converted to
real numbers). We have
$$
 \|b(A_0)-b(A_\sharp)\|<2\cdot10^{-14},\qquad
 \min(t_j-\ell_j,u_j-t_j)>3.4\cdot10^{-8}\sqrt j
 \quad\text{at all stored orders}.                                  \tag{7}
$$
Further, $.184<y^0_1<.19$ and $y^0_2<.072$. All segments of warning
laws used below join two points of the form $y^d$ or $x^2$ for
$x\in\mathcal C$ at the same $d$. In particular all satisfy the
hypotheses of (4). We have
$$
 \|t^2-y^d\|<5\cdot10^{-11},\qquad
 \sup_{x\in\mathcal C}\|x^2-y^d\|<1.1\cdot10^{-6}.                   \tag{8}
$$
For every such segment and any law $y$ on it, the output has inverse
moment at most 5. Indeed
$$
 E(1-U)^{-1}=1+E D\,(E A^{-1}-1)
             =1+\exp\!\left(d\sum_{j\ge2}y_j\right)-\exp(-d y_1).
$$
The checker bounds $\sum_{j\ge2}y^0_j$ by .21 (each atom contributes
$r^i+r^{-i}-2$ before averaging); for $x^2$ use
$\sum_{j=2}^{1593}u_j^2+4u_{1593}<.21$ where missing orders take the
last stored upper endpoint. The extra factor $d_0/d$ in the first
bound is harmless since $d_0<6.401$ and $\exp(6.401\cdot.21)<4$.
In particular $t\in\mathcal C$.

For the score at the two ends the only numerical information needed is
$$
 F_d=V_0-\frac{4d_0}3\sqrt{d_0/d}\sum_{j\ge1}(y^0_j)^{3/2}/j,
 \qquad F_{d_-}<-5.4\cdot10^{-12},\qquad F_{d_+}>4\cdot10^{-15}.     \tag{9}
$$
The vector $\sqrt{y^d}$ need **not** be the moments of any prior.

## 4. Two probes

Let $W_j$ be the upper endpoint of the last stored order at most
$\min(j,63)$. This diagonal operator (not the two-arm function) obeys
$0<W_{63}\le W_j\le W_1<.43$, and $x_j\le W_j$ throughout $\mathcal C$.
Put
$$
 \beta=12.80036\ge 2d,\qquad \rho=.925,\qquad \tau=.0806,\qquad
 \Lambda_j=(\beta W_j-\tau)_+ .
$$
The positive diagonal of $\Lambda$ is exactly $1,\ldots,62$. We prove
throughout the above segments that
$$
 \beta\|\sqrt W K\sqrt W\|\le\rho .                                  \tag{10}
$$
It suffices to prove $\|\sqrt\Lambda K\sqrt\Lambda\|\le\rho-\tau$.
Indeed, split $\beta W h=u+v$ with $u=\Lambda h$. By the finite
test and $0\le K\le I$, respectively,
$\langle u,Ku\rangle\le(\rho-\tau)\langle h,u\rangle$ and
$\langle v,Kv\rangle\le\tau\langle h,v\rangle$. Expand the nonnegative
$K$-square of $\tau u-(\rho-\tau)v$ to obtain
$\beta\langle Wh,KWh\rangle\le\rho\langle h,Wh\rangle$.
Only the displayed bound on the low block needs numerical verification;
using $B$ there in place of $K$ without any correction would be too crude.

Let $Y=B-K$, so $0\le Y\le I$. Use two columns $P_a=e(p_a)$,
$p_1=.31, p_2=.78$, each of norm $<1$, and let $P$ denote this two-column
map. The checker forms the first 132 coefficients $D_{ia}$ of
$$
 \langle e(p),(B-K_\sharp)e(p_a)\rangle
$$
as a power series in $p$, where only the displayed probes of
$K_\sharp$ from (1) are used. The absolute error per coefficient is
less than $2\cdot10^{-17}$. In ordinary coordinates this includes the
weight $1/i$ for the output of (1). For $B$ in (3), (4), use
$$
 L_{ik}=[p^i](p/(2-p))^k=\binom{i-1}{k-1}2^{-i}
 \quad(1\le k\le i),
$$
zero otherwise for $i\ge1$. In $G_0$ multiply $L_{i,2k}$ by
$(p_a/(2-p_a))^{2k}/k$, $k\ge1$. In $G_1$ use $L_{i,2k}-L_{i,2k+1}$
against $(1-Q)Q^{2k}-\mathbf1_{k=0}$, $Q=p_a/(2-p_a)$, $k\ge0$.
These formulas also give the finite Gram coefficients $B_{ij}$ by
extracting the coefficient at the second argument instead of evaluating.

By (6)–(8), the full arm differs from $A_\sharp$ by less than
$7.1\cdot10^{-6}$ in the $b$ metric, so (5) costs less than
$4.1\cdot10^{-5}$ in output norm. Therefore, on vectors supported on
the first 132 coordinates,
$$
 |\langle h,Y P_a\rangle-h^\top D_a|\le5\cdot10^{-5}\|h\| .
$$
In the real symmetric matrix $M$ form the symmetrization of
$(\sum_{i\le132}p_b^iD_{ia})_{ba}$, add $.0002 I$, and truncate at 15
decimal places. The discarded probe norm is at most
$.78^{133}/\sqrt{133(1-.78^2)}<10^{-14}$. Using the sharper
$4.1\cdot10^{-5}$ column error with the stated coefficient rounding
gives $\|M-.0002I-P^*YP\|<10^{-4}$ in Euclidean operator norm.
For $h$ supported on $1,\ldots,62$ and any $v\in\mathbb R^2$ expand
$\langle h-Pv,Y(h-Pv)\rangle\ge0$:
$$
 \langle h,Kh\rangle\le h^\top B h-2h^\top Dv+v^\top Mv+.0001\|h\|^2.
$$
Indeed the column error is bounded by
$2\sqrt2\cdot5\cdot10^{-5}\|h\||v|\le.0001(\|h\|^2+|v|^2)$.
Here $h^\top B h$ means the coefficient form $\sum h_i B_{ij}h_j$.
Minimize in $v$. The checker verifies $M\succ0$ and, on the first 62
indices,
$$
 \operatorname{diag}_i\left[\frac1i\left(\frac{\rho-\tau}{\Lambda_i}
        -.0001\right)\right]-(B_{ij})+ D M^{-1}D^\top \succ0 .         \tag{11}
$$
This proves (10). In particular there is no differentiated numerical
quadrature and no replacement of the full operator by a finite matrix
in operator norm.

## 5. Selection and the two signs

Write $N(h)=\|\sqrt W h\|$. From (2) and (10), for any $x,x'$ in
$\mathcal C$,
$$
 N(S_d x-S_d x')\le (d\rho/\beta)\|W^{-1/2}(x^2-x'^2)\|
                   \le \rho N(x-x').                                \tag{12}
$$
Here the segment joins **warning laws**, not priors. The norm $N$ on
this class gives exactly weak convergence: monomials determine a law
on the compact unit interval, and the tails of the squared norm past
$J$ are at most $4/J$ by the inverse cap. The class is compact since
the cap is preserved by lower semicontinuity on $[0,1]$, with infinite
value at 1. In particular the closed subset
$$
 \mathcal C_*=\{x\in\mathcal C:N(x-t)\le R_*\},\qquad R_*=3\cdot10^{-9}
$$
is complete and contains $t$. If $x\in\mathcal C_*$, then
$\|x^2-y^d\|\le 2\sqrt{.43}R_*+5\cdot10^{-11}$. Thus (2) and $K\le I$
give $\|S_d x-t\|<2.6\cdot10^{-8}$. At order $j$ the error is at most
$\sqrt j$ times this, so (7) and the inverse cap give $S_d x\in\mathcal C$.
By (12) and the same bound from $t^2$ to $y^d$,
$$
 N(S_d x-t)\le \rho R_*+d\sqrt{.43}\,5\cdot10^{-11}<R_* .
$$
Contraction now gives existence in $\mathcal C_*$ and uniqueness in
$\mathcal C$. The fixed law depends Lipschitz continuously on $d$ in
$N$: use (2) on a common padded rate to obtain
$\|S_d x-S_{d'} x\|\le|d-d'|\|x^2\|$ uniformly for $x\in\mathcal C$,
then absorb the coefficient $\rho$ in (12).

For two such fixed laws $x,x'$ at $d,d'$, respectively, the tangent of
$V$ at $d x^2$ in (2) gives
$$
 \Gamma_{d'}(x')-\Gamma_d(x)
 \ \ge\ \tfrac23(d'-d)\langle x,x^2\rangle
     -\tfrac{2d'}3\sum_{j\ge1}(x_j-x'_j)^2(x_j+2x'_j)/j .
$$
The last sum is at most $3N(x-x')^2$. Exchanging the two laws proves
differentiability in the interior with derivative
$\tfrac23\langle x,x^2\rangle>0$ with respect to $d$, and continuity
at the endpoints. It remains to certify both signs.

Let $z=\sqrt{y^d}$ and $D(a,b)=(a-b)^2(a+2b)$ for nonnegative scalars.
The two tangents in (2), now at $y^d$ and at the fixed point's warning
law $x^2$, give
$$
 \sum_{j\ge1}\frac{D(t_j,z_j)-D(t_j,x_j)}j
 \le\frac3{2d}(\Gamma_d(x)-F_d)
 \le\sum_{j\ge1}\frac{D(x_j,z_j)}j.                                 \tag{13}
$$
The lower price is at least $-3R_*^2$. On the upper side use the identity
$$
 D(x,z)=D(x,t)+D(t,z)+3(x-t)(t^2-z^2)
$$
coordinatewise. The first term sums to at most $3R_*^2$. For the
second, $\|t-z\|^2\le\sum_j|t_j^2-y_j^d|/j$. Through $J=10^8$
Cauchy–Schwarz and (8) bound this last sum by
$\sqrt{J}\,5\cdot10^{-11}$. The remaining terms cost at most $10/J$
since $\sum_j(t_j^2+y_j^d)\le10$ by the inverse budgets. No evaluation
at order $J$ is required. Thus $\|t-z\|<10^{-3}$ and
$$
 \sum_j D(t_j,z_j)/j\le 2\|t-z\|\|t^2-y^d\|<10^{-13}.
$$
The cross term costs at most $3\|x-t\|\|t^2-y^d\|$ and
$\|x-t\|\le R_*/\sqrt{.006}<4\cdot10^{-8}$. Hence
$-1.2\cdot10^{-16}\le\Gamma_d(x)-F_d\le5\cdot10^{-13}$.
This proves the claim by (9).

## 6. Integer verification details

Run `python3 -I -B real-grid.py` in this directory (standard library,
Python 3.10 or later, assertions on). The input data are in the source;
there are no random choices or floating-point operations in the check.
In the release tree the script also compares the 72 triples with the
Lean source; this consistency check is independent of the inequalities.
Here is a rounding ledger so that the integer comparisons can be read
as inequalities for the real model. All indicated slack is included in
(7)–(11). Write $Q=10^{72}$ for the working denominator; a floor loses
less than $1/Q$ in real units. Repeated squaring for $x^n$ on the unit
interval with exact grid input loses at most $n/Q$, by expanding the
multiplication tree. For input error $\epsilon$ add $n\epsilon$.

1. **Compound Poisson law.** Write $w_i$ for the pulse probabilities
   and $a_i=\Pr(A_0=r^i)$. Differentiating the generating function
   $\exp(d_0(\sum w_i z^i-1))$ gives
   $a_0=\exp(-d_0(1-w_0))$ and
   $a_j=(d_0/j)\sum_{i=1}^j i w_i a_{j-i}$. Compute lower bounds at
   denominator $Q$ to 860 by rounding down. For $a_0$ use the reciprocal
   of the positive exponential series, rounded upwards by Horner through
   152, adding $1/Q$ since $2\cdot7^{153}/153!<1/Q$. The missing mass
   is below $10^{-19}$, and the missing first moment below $10^{-16}$,
   by subtraction from the exact total 1 and $d_0\sum i w_i$. All terms
   in that last total are exactly on the working grid. Put the missing
   mass at 0. In the $b$ metric the change costs at most the missing
   first moment since $\|e(1-r^i)\|=\sqrt{-i\log r}\le i$.
   In $V_0$ the change costs at most twice the missing mass times
   $E[-\log A_0]<4$ (bound a pair by its other arm, and use
   $\sum i w_i<16$).

2. **Prices and arm compression.** The same routine computes the price
   for a law and for the signed difference between this law and the
   compressed arm. The latter price is the **squared** distance between
   $b$ vectors by $-\log(1-pq)=\sum_{j\ge1}(pq)^j/j$. For $i\le j$,
   $-\log W(r^i,r^j)=-i\log r-\log(1+(1-r^i)r^{j-i})$.
   Use $\log(1+u)=\log(3/2)-\sum_{n=1}^{72}(1-2u)^n/(n3^n)$
   with error below $3^{-72}$. The constants $-\log r,\log(3/2)$
   use the positive logarithmic series through 161 with truncation
   and rounding together below $2/Q$. After monomial expansion, truncate
   each coefficient to the working grid; their absolute sum is below 10.
   For a signed table $a$ of total variation at most 2 form
   $B_i(k)=a_i+r^kB_{i+1}(k)$ in descending order and use
   $2B_i(k)-a_i$ to count the diagonal once. The rounding error on
   $B_i$ is at most $860(1+2\cdot72)/Q$ and on $(1-r^i)^k$ at most
   $861\cdot72/Q$. Even allowing $10^{10}/Q$ per summand, the total
   error including the polynomial remainder is below $10^{-31}$.
   The signed price is below $2\cdot10^{-28}$, giving (7) since
   $10^{-16}+\sqrt{2\cdot10^{-28}+10^{-31}}<2\cdot10^{-14}$.

3. **Endpoints.** Sum $(y^0_j)^{3/2}/j$ through $N=12000$. Error in each
   moment is at most $(861N+35)/Q$; for a square root take the square
   root of the error plus $1/Q$ for integer truncation. All arithmetic
   errors in the price comparison other than the arm omission above
   total less than $10^{-26}$. With $z_*=1-r^{377}<1-6\cdot10^{-6}$,
   the remaining positive sum is at most
   $(y^0_N)^{3/2}/(N(1-z_*))$. The code pads the inputs for this tail by
   $10^{30}/Q$ and adds the same to the output. The uncorrected partial
   at the left gives an upper bound below $-5.6119\cdot10^{-12}$ and
   the tail-corrected result at the right exceeds $4.49\cdot10^{-15}$
   before charging the arm omission. The checker requires (9) after
   charging $10^{-17}$ on either side, more than both errors combined.

4. **Compressed outputs and probe precision.** Each compressed arm is
   at least $r^{860}>10^{-12}$. Even with a probe the denominator is
   above $10^{-13}$. Since powers of $r$ in an arm cost at most $860/Q$,
   using even the reciprocal squared in a quotient error bound gives
   less than $10^{-40}$ error in the individual posterior. All powered
   averages through order 70656 (at most $84^2$ pairs) and the three
   terms of (1) at orders through 132 have error below $10^{-27}$.
   Combined with rational input (3) and truncation to 17 places this
   gives the coefficient bounds in §4. The inverse cap of this output
   is checked directly as $1+EA_\sharp(E A_\sharp^{-1}-1)<5$.

5. **Residual.** Write $t^\sharp$ for this compressed-law output.
   On the 445 distinct orders in the union of the stored orders and
   $i\,2^\ell$ ($1\le i\le69,\,0\le\ell\le10$), the error
   $|(t^\sharp_j)^2-y^0_j|$ is below $2.37\cdot10^{-12}$. At all 72
   stored orders the margin in $t^\sharp$ exceeds
   $3.5\cdot10^{-8}\sqrt j$ before the negligible rounding error; use
   (5) to obtain (7). At $J=65536$, $t^\sharp_J<1.1\cdot10^{-7}$ and
   $y^0_J<1.7\cdot10^{-12}$; this also gives the stated tail inputs
   in §5 by (5).

   Here is why the 445 tests suffice through $J$. Both terms at order $j$
   are moments $E Z^j$ of a single random number in $[0,1]$: use the
   product of two independent compressed outputs for the first and the
   pulse hit for the second. Thus a **one-sided** pointwise interpolation
   error costs its width only once, even for the difference of laws.

   For an untested $j$ choose $H=2^\ell$ with $32\le k=\lfloor j/H\rfloor
   \le63$, and set $t=4+(j-kH)/H$, $n=Ht$. The ten tested orders are
   $H(k-4+i)$ for $0\le i\le9$. For a point $0<z\le1$ put $x=z^H$ and
   $P(x)=\sum_{i=0}^9\binom ti(x-1)^i$. The coefficients of $x^i$ in
   $P$ are the Lagrange weights at $t$ on $0,\ldots,9$: as polynomials
   in $t$ they have degree at most nine and at each of these ten integers
   $P(x)=x^t$. Only integer powers of $z$ are needed.

   Put $b=-\binom t{10}\ge0$, $R=P(z^H)-z^n$ and $D=z\,d/dz-n$.
   The consecutive binomial coefficients telescope to give
   $DR=-10Hb(1-x)^9$. For $U=b(1-x)^{10}/x$ we also have
   $DU=DR-Hb(1+t)(1-x)^{10}/x$. Both $R$ and $U-R$ vanish at 1 and
   have nonpositive $D$-image, so dividing them by $z^n$ gives decreasing
   functions. Hence $0\le R\le U$. Multiplying by $x^{k-4}$ bounds the
   error for $z^j$ by
   $$
     b\,x^{27}(1-x)^{10}
     \le \frac{873}{10!}(27/37)^{27}(10/37)^{10}<1.02\cdot10^{-13}.
   $$
   Here pairing the ten factors around $4.5$ gives $10!b\le(945/32)^2$.
   At $z=0$ every queried power vanishes. Each central weight has absolute
   value at most one (pair roots around its node); compare each other
   weight with the central one on its side to bound their total absolute
   sum by $2+2\sum_{i=1}^4 4!5!/((4-i)!(5+i)!(i+1))<2.9$.
   The residual is therefore below $7\cdot10^{-12}$ through $J$.
   The sum of the metric weights through $J$ is below 13. Beyond $J$
   the squared norm costs at most
   $(4(t^\sharp_J)^3+(y^0_J)^2/(1-z_*))/J$. This gives norm below
   $3\cdot10^{-11}$. The nominal correction costs at most
   $2\sqrt2\cdot 2\cdot10^{-14}$ by (5), and the rate correction costs
   at most $8\cdot10^{-12}$ since $\|y^0\|\le\sqrt{\sum y^0_j}<1$.

6. **All priors in the box.** Bound each missing moment through 1593
   from above by the chord joining adjacent upper endpoints, from below
   by monotonicity and extrapolation of the previous and next secants
   when available, with lower endpoints at the near and upper endpoints
   at the far nodes (moments are convex in the order). The sum of
   worst squared deviations of $x_j^2$ from $y^0_j$, weighted by $1/j$,
   through 1593 is below $(1.06\cdot10^{-6})^2$. For the tail add at most
   $(4u_{1593}^3+(4\cdot10^{-9})^2/(1-z_*))/1593$ since
   $y^0_{1593}<4\cdot10^{-9}$. Including the rate correction gives (8).

7. **Definiteness.** The three entries of $M$ in upper triangle order
   in units of $10^{-15}$ are
   $(11949475416057,36545390375846,180692338599071)$.
   Test (11) by exact rational formation followed by integer elimination.
   Initially truncate its lower triangle, interpreted symmetrically, at
   denominator $10^{20}$, and subtract 62 units from the diagonal.
   At each pivot subtract the floored Schur correction and subtract 62
   units again from the new diagonal. In each step the operator norm
   of the rounding error in grid units is at most the dimension by the
   row-sum bound. Thus the rounded matrix is a lower bound at each
   comparison, and positive pivots certify positivity by backward
   induction. The smallest lower pivot exceeds .0270.

The calculations select an actual probability law. A low-dimensional
spectral test alone would not suffice: the common center, the uniform
response on the interpolating warning laws, and the score comparisons
on those same laws are each needed.

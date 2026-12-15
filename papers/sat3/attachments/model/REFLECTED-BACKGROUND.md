# Adding background can only reduce a reflected response

For a reflected query, the two-mark response is already a Gram form.
One more structural fact suffices to control it at **every** intensity:
a single mark tested against itself has at most linear growth along a
ray. All mixed differences then have alternating signs in matrix order.
For the SAT star this removes the coefficient-by-coefficient comparison
after freezing a common background. It controls additions of independent
backgrounds, not signed replacements of one background by another.

## 1. The finite algebra

Let $G$ be an additive commutative monoid of backgrounds, and $X$ any set of
marks. Let $K_{ij}(t)$ be a real symmetric kernel with $i,j\in X$,
$t\in G$. Assume **translated reflection positivity**:
$$
 \big[K_{i_p i_q}(t+u_p+u_q)\big]_{p,q}\succeq0                    \tag{1}
$$
for all finite choices of marks, shifts $u_p\in G$ and $t\in G$. Assume
only the diagonal budget
$$
 K_{ii}(t+nr)\le C+Dn,\qquad n=0,1,2,\ldots                       \tag{2}
$$
with $C,D$ allowed to depend on $i,t,r$. Write $\delta_r K(t)=K(t)-K(t+r)$.

**Theorem.** Every $\delta_{r_1}\cdots\delta_{r_j}K$ satisfies (1)
and (2). In particular
$$
 0\preceq K(t+r)\preceq K(t)\preceq K(0),\qquad
 K(t)-K(t+r)-K(t+s)+K(t+r+s)\succeq0 .                            \tag{3}
$$
A second independent background therefore reduces how much the first
can decrease the response. For smooth intensities, divide mixed
differences by their step sizes and pass to the limit: every mixed
partial derivative of order $j$ has sign $(-1)^j$ in matrix order.
At a boundary use derivatives from within the cone.

**Proof.** Fix a list in (1) with real coefficients $c_p$. Write $g_n$
for its quadratic form with base $t+nr$. Applying (1) to two copies of
the list, one shifted by $nr$, gives for all real $a$
$$
 2ag_n\le a^2g_0+g_{2n}.
$$
Using instead a shift of $r$ and base $t+nr$ gives
$2g_{n+1}\le g_n+g_{n+2}$. If $g_1-g_0=b>0$ then $g_n\ge g_0+nb$.
A linear budget $g_n\le C'+D'n$ is impossible: fix $a>0$ with
$ab>D'$ and take $n$ large in the first inequality.

First apply the argument to a single mark, using (2). This shows that
each diagonal can only decrease under translation. For an arbitrary
list the quadratic form is bounded by its length times the sum of the
weighted diagonal terms $c_p^2 K_{i_pi_p}(t+nr+2u_p)$, by two-point
positivity. Thus $g_n$ even has a constant budget. Apply the argument
again: $g_0-g_1\ge0$ is precisely (1) for $\delta_r K$. That kernel
inherits the budget since the subtracted diagonal is nonnegative.
Repeat. No representation theorem, spectral calculus or differentiability
was used.

[Lean: complete_of_diagonal](../../../../lean/lean-4.34.1/Response/QRS/Reflection.lean)
proves the translated quadratic-form theorem for arbitrary $G$ and
finite lists. It uses only quadratic forms, so explicit symmetry is
not needed there.

## 2. Application to independent warning backgrounds

A background is a list of nonnegative intensities of independent
Poisson warning types, the same intensities on each of two arms.
For each type a warning has prior $x<1$ and posterior $p\in[0,1]$,
with $E[p\mid x]=x$ and finite $E[-\log(1-x)]$. The two arms are
independent. A mark is a signed difference of warning laws with a
common prior of finite log price. Distinct marks and types may have
different priors. Use $W,w$ as in [the response](FIRM-RESPONSE.md#1-statement).

Define $K_{ij}(t)$ to be the signed expectation of $\ell(W/w)$
after adding one mark of each type $i,j$, independently placed on
uniform sides, to background $t$. This kernel does **not** include
any Poisson rate factor. In the notation of
[reflection, §1](../sign/REFLECTION.md), $H=(2\lambda)^2K$ along a
segment with fixed per-arm rate $\lambda$.

*Reflection.* For each entry of (1) take independent half-stars with
intensities $t/2+u_p$ and $t/2+u_q$, each carrying its own mark.
Reversing the second pair of arms preserves its law. The combined
background has intensity $t+u_p+u_q$ by Poisson addition. The
half-star Gram expansion of [reflection, §1](../sign/REFLECTION.md)
therefore proves (1) for bounded prior reciprocals. This construction
does not require a common mixing line across the rows.

To remove the reciprocal restriction, replace every prior and posterior
warning by $(a x,a p)$ with $a\uparrow1$. At each $a<1$ the arm
reciprocals have finite means by Poisson multiplication. For each of
the four unsigned terms of a marked pairing, condition on the counts,
sides and priors. The limiting prior survival $w$ is positive. Posterior
integration therefore passes to the limit at fixed priors by the bound
$W_a/w_a\le1/w$. The resulting conditional entropy is between zero
and $-\log w$ by [the log price](LOG-PRICE.md#1-the-price-and-its-two-decompositions).
This has finite expectation since $w$ dominates the first prior arm
survival. Dominated convergence of these conditional integrals gives
entrywise convergence, which preserves finite positive semidefiniteness.

*Budget.* If type $j$ has mean log price $B_j$, and the two marks
use priors of prices $B_i',B_k'$, each unsigned entropy at intensity
$t$ is at most $\sum_j t_j B_j+B_i'+B_k'$: again use the first arm.
This proves (2) on all rays. It also justifies every indicated
derivative by the Poisson series, whose coefficients at fixed counts
are bounded by an affine function of the counts.

*Empty background.* With no old warnings, two marks on the same
side give zero entropy. On opposite sides, the likelihood is
$(1-pp')/(1-xx')$. By the centered series (1) of
[the log price](LOG-PRICE.md), its signed pairing gives
$$
 K_{ik}(0)=\tfrac12\langle d_i,d_k\rangle,\quad
 (d_i)_{s,t}=\Delta_i E[p^s x^t],\quad
 \langle f,g\rangle=\sum_{s\ge2,\ t\ge0}\frac{f_{s,t}g_{s,t}}{s(s-1)} .
$$
Here $\Delta_i$ means the difference of the two laws defining the
mark. Their differences are square summable even if their uncentered
moments are not: each deficit $E[(p-p^s)x^t]$ is in $[0,1]$ and its
weighted sum is at most the prior log price.

Consequently the Hessian on a warning segment always satisfies
$0\le H_{ii}\le2\lambda^2\|d_i\|^2$. This proves the needed
upper bound for [the firm response inequality](FIRM-RESPONSE.md)
directly from the same reflection positivity that gives its sign.
More generally (3) compares **arbitrary independent additions**
rather than just an empty and a full background.

**Scope.** The abstract mixed-difference theorem is formalized. Its
multi-background SAT instantiation, the weakening to finite log
prices, and differentiation in the background variables here are
mathematical deductions, not an additional Lean verification of the
SAT process. The conclusion does not order a fixed-rate interpolation
that removes one type while adding another.

## 3. Fixed counts: positive exponential sums with a uniform error

For a SAT replacement path, use two independent types with per-arm
rates $\lambda x,\lambda y$ and eventually take $x=1-t$, $y=t$.
Let $C(k,l)$ be the **unscaled** two-mark matrix conditional on
exactly $k,l$ background warnings in total, each independently placed
on a uniform side. The marks themselves are extra. Thus
$$
 K(x,y)=E\, C(\operatorname{Pois}(2\lambda x),
                    \operatorname{Pois}(2\lambda y))
$$
with independent counts. In this section the arguments of $K$ denote
the rate multipliers.

There is a direct finite positive approximation for every integer
$m\ge1$. Let $S,T$ add one count of the first, second type. Write
$P=(I+S)/2$, $Q=(I+T)/2$. Define the matrices
$$
 B_{ab}=\binom ma\binom mb
 [P^{m-a}(I-P)^a Q^{m-b}(I-Q)^b C](0,0),\qquad 0\le a,b\le m .
$$
They are positive semidefinite and sum to $C(0,0)$. Put
$$
 K_m(x,y)=\sum_{a,b} B_{ab}\exp[-4\lambda(ax+by)/m].
$$
Then for all $x,y\ge0$,
$$
 \begin{aligned}
 0&\preceq K_m(x,y)-K(x,y)
      \preceq \frac{8\lambda^2(x^2+y^2)}m C(0,0),\\
 e^{-4\lambda(x+y)} C(0,0)&\preceq K(x,y)\preceq C(0,0).          \tag{4}
 \end{aligned}
$$

**Why the fair mixtures are positive.** The half-star construction
at fixed counts proves (1) for $C$ **at base zero**: just combine
the counts in each pair of rows. Scaling as in §2 handles unbounded
prior reciprocals. The unsigned budget bounds even the absolute
diagonal entries by affine functions of both counts. An arbitrary
common odd shift need not split into equal halves, so do not assume
positivity for such a shift.

For a fixed test in (1) and count direction $r$, let $g_n$ denote the
quadratic form with base $nr$. The even subsequence is a translated
Gram test: a base of $2nr$ is shared by adding $nr$ to each half.
Hence $g_2\le g_0$ by §1. The two-copy tests now give
$\pm2g_1\le g_0+g_2$, so $|g_1|\le g_0$. Thus $(I\pm S)/2$
and $(I\pm T)/2$ preserve the zero-base property and inherit
linear absolute diagonal budgets. Iterate to obtain the assertion
for $B_{ab}$. This fixed-count step is
[formalized](../../../../lean/lean-4.34.1/Response/QRS/LazyReflection.lean).
It applies to any additive commutative monoid of counts.

**Why the error has a sign.** Thinning a Poisson number of fair
choices between doing nothing and adding one count gives
$$
 K(x,y)=E[P^N Q^M C](0,0),
 \qquad N\sim\operatorname{Pois}(4\lambda x),\quad
 M\sim\operatorname{Pois}(4\lambda y).
$$
Independently assign the $N$ choices uniformly to $m$ slots, and the
$M$ choices to a separate set of $m$ slots. Let $N',M'$ be the
numbers of occupied slots. Each slot is empty independently with
probability $e^{-4\lambda x/m}$ or $e^{-4\lambda y/m}$.
Expanding the product of the two binomials shows that
$E[P^{N'}Q^{M'}C](0,0)=K_m(x,y)$, since one slot contributes
$P+e^{-4\lambda x/m}(I-P)$ or its analogue.

The matrix $[P^n Q^l C](0,0)$ decreases in each count and lies
between zero and $C(0,0)$ by the positive fair mixtures. Replacing
$N,M$ by $N',M'$ therefore increases the value only on a collision.
Its probability is at most
$E[N(N-1)+M(M-1)]/(2m)=8\lambda^2(x^2+y^2)/m$.
This gives the first line of (4); the second follows by bounding each
exponential and taking the limit.

**Consequence for a replacement segment.** At $x=1-t,y=t$ each
summand is a fixed positive matrix times $\exp(zt)$, with
$z=4\lambda(a-b)/m$ in $[-4\lambda,4\lambda]$. The convergence
is uniform, **including both endpoints**. Apply the scalar matrix
price of [reflection, §5](../sign/REFLECTION.md#5-the-full-endpoint-by-a-finite-matrix-argument)
to each exponential and sum, reinstating the constant factor
$(2\lambda)^2$ for the rate-normalized marks. The endpoint evaluations
and integrals pass to the limit directly. This replaces the finite
spectral decomposition, the possible endpoint remainder and the
interior mesh estimate **for this Poisson application**. The older
proof works for a general segment with midpoint positivity alone.
The signed exponents here need not have one sign: the argument does
not assert monotonicity in $t$.

The positive count-shift step, not the collision estimate or its SAT
instantiation, is the Lean endpoint of this section.

## 4. The sharp bound from one count

For stability we need neither the finite approximation nor both
background types. A single old warning already gives a quantitative
bound on the response at every rate.

Fix a reflected test with a fixed count of extra objects. Let $g_n$ be
its value at count $n$ and let
$$
 H(t)=e^{-t}\sum_{n\ge0}\frac{t^n}{n!}g_n .
$$
Assume the Hankel matrices $[g_{i+j}]_{0\le i,j\le m}$ are positive
semidefinite for every $m$, with $|g_n|\le C+Dn$. In particular,
**no positive sign is assumed for odd counts**. By the two-copy
estimate of §3, $|g_n|\le g_0$; if $g_0=0$ every value vanishes.
Otherwise put $q=g_1/g_0\in[-1,1]$. For $t\ge0$,
$$
 \boxed{\quad
   e^{(q-1)t}\ \le\ \frac{H(t)}{g_0}\
   \le\ \frac{1+q}{2}+\frac{1-q}{2}e^{-2t}.
 \quad}                                                         \tag{5}
$$
These are the best bounds from just $g_0,g_1$ in this abstract class.
The lower bound is attained by $g_n/g_0=q^n$. For the upper bound take
a mixture of $1^n$ and $(-1)^n$ with weights $(1\pm q)/2$. Each sequence
of powers has rank-one Hankel matrices.

**Proof.** Let $S$ add one count and put
$b_n=[(I+S)^n g]_0=\sum_j\binom nj g_j$. The sequence
$(I+S)^n g$ is again reflected by §3, so $b_{n+1}\le2b_n$.
On its first two rows test the coefficients $(-q,1)$. This gives
$$
 b_{n+2}-2(1+q)b_{n+1}+(1+q)^2 b_n\ge0.
$$
Since $b_1=(1+q)b_0$, induction gives $b_{n+1}\ge(1+q)b_n$.
Thus $(1+q)^n g_0\le b_n\le 2^{n-1}(1+q)g_0$ for $n\ge1$.
Multiply the absolutely convergent exponential series to obtain
$e^{2t}H(t)=\sum_n b_n t^n/n!$ and sum these bounds, keeping $b_0$
separate. [PoissonReflection](../../../../lean/lean-4.34.1/Response/QRS/PoissonReflection.lean)
proves (5) and the uniform bounds for arbitrary translated-row tests.
The examples above and the application below are mathematical arguments.

### How much one warning attenuates the response

For the actual two-arm star, take one background law $(x,p)$ and set
$$
 L=\frac{1-p}{1-x},\qquad \rho=E\sqrt L.
$$
This is the affinity between the ordinary warning law and the law
weighted by survival likelihood. Since $E[L\mid x]=1$ we have
$0<\rho\le1$, with equality at one exactly for $p=x$ almost surely.

For a finite combination of signed marks as in §2, let $g_n$ be its
two-mark quadratic form with $n$ old warnings, each on an independent
uniform side. Then
$$
                       |g_n|\le \rho^n g_0.                       \tag{6}
$$
First take priors bounded away from one. Put **all** $n$ old warnings
into one half, with their values and sides fixed. The opposite half
is empty apart from its mark. Thus the desired pairing is between the
modified and the original mark vectors in the reflection Gram space.
By [common multiplication of the arms](../sign/REFLECTION.md#3-read-the-marks-in-real-coordinates),
the squared norm of the modified vector is at most
$(\prod_{i=1}^n L_i)g_0$: both background arm factors enter through
their product. Cauchy–Schwarz with the original vector gives an
absolute bound $g_0\prod_i\sqrt{L_i}$. Average **after** this step;
independence gives (6). The same prior cutoff as in §2 removes the
boundedness restriction for finite log prices. Indeed after scaling
by $r\uparrow1$, $\sqrt{(1-rp)/(1-rx)}\le1+\sqrt L$, so the affinities
also converge.

The sequence $g_n/\rho^n$ is reflected: its Hankel matrices are
obtained by multiplying each row and matching column $i$ by
$\rho^{-i}$. By (6) it is bounded. Apply (5) at intensity $\rho t$
and restore the factor $e^{(\rho-1)t}$. For $g_0>0$, $q=g_1/g_0$,
$$
 e^{(q-1)t}\le\frac{H(t)}{g_0}\le
 \frac{1+q/\rho}{2}e^{-(1-\rho)t}
 +\frac{1-q/\rho}{2}e^{-(1+\rho)t}.                                \tag{7}
$$
In particular, in every direction the old interval $[e^{-2t},1]$
shrinks to $[e^{-(1+\rho)t},e^{-(1-\rho)t}]$.
The rate $t$ counts both arms together, so $t=2\lambda$ in §2.
For the three-SAT pair law,
$\rho=E\sqrt{1-XX'}+\kappa/(2\lambda)$ with the price (7) of
[the main proof](../../README.md). This gives that price an intrinsic
meaning, not a replacement for the tighter weighted numerical bounds.

### A strict two-sided estimate for each pair of different channels

Use the notation $d,e$ for the input and output moment differences
of [the fixed-prior theorem](FIRM-RESPONSE.md). For $\lambda>0$ let
$\rho_h=(1-h)\rho_0+h\rho_1$, the affinity of the whole-warning
mixture at $h$. Define
$$
 a=\int_0^1e^{-2\lambda(1+\rho_h)}\,dh,\qquad
 b=\int_0^1e^{-2\lambda(1-\rho_h)}\,dh .
$$
Then
$$
 \boxed{\quad\langle e-\lambda a d,\lambda b d-e\rangle\ge0.\quad} \tag{8}
$$
Indeed with bounded prior reciprocals, (7) bounds the normalized
integrated two-mark form on every direction $f$ between
$a\|f\|^2$ and $b\|f\|^2$. Subtract $a$ times the moment Gram form.
Call the difference $B$ and let $z=e/\lambda-ad$. The first-mark
identity gives $B(d,f)=\langle z,f\rangle$ on the span of the two
directions. Testing $B$ on $z-(b-a)d$ and using
$B(z,z)\le(b-a)\|z\|^2$ gives (8), since $b>a$. General common
priors $x<1$ use the strong input and weak output limits of
[§3 there](FIRM-RESPONSE.md#3-removing-the-cutoff); the affinities
converge as above, and the squared output norm is lower semicontinuous.

If the two laws differ, at least one is informative, so
$e^{-4\lambda}<a<b<1$. Hence both inequalities in the uniform
bound become **strict** for each such pair:
$$
 \lambda e^{-4\lambda}\|d\|<\lambda a\|d\|\le\|e\|
       \le\lambda b\|d\|<\lambda\|d\|.
$$
There is no conflict with dilution sharpness: in the dilute limit
both affinities tend to one.

## 5. Optimal constants for the actual two-arm stars

The uniform stability factors are best possible **on probability
laws**, not just abstract reflected tests. For every $\lambda>0$,
$$
 \boxed{\quad
 \inf\frac{\|e\|}{\|d\|}=\lambda e^{-4\lambda},\qquad
 \sup\frac{\|e\|}{\|d\|}=\lambda .
 \quad}                                                        \tag{9}
$$
This holds separately for the [prior update](PRIOR-INVERSION.md)
and the [tilted update on calibrated laws](FIRM-RESPONSE.md), each in
its own moment norm. Take distinct inputs at finite distance, with
the same prior within each calibrated pair. Finite supports suffice
to approach either bound. Their priors vary between examples.

The idea is to make **one old warning shift the test by one place**.
Long strings with alternating signs almost reverse, and strings with
constant signs almost repeat. Formula (5) then controls every rate.

### From one old warning to the actual update

Write all marks in **survival** coordinates, so a survival $x$ means
rejection probability $1-x$. Take the background to be deterministic
survival $a\in(0,1)$, both prior and posterior when applicable. Let $D$
be a signed difference of two warning laws $\gamma_1-\gamma_0$. Write
$g_n$ for the two-mark test with direction $D$ on both marks and $n$
old warnings. The cost is $-\log w$ for priors and $\ell(W/w)$ for
calibrated inputs. Use independent uniform sides for all warnings,
including the marks. At zero count $g_0$ is half the squared moment
norm of $D$. Both kernels satisfy the fixed-count reflection test,
by §2 and [the prior reflection argument](PRIOR-INVERSION.md#2-the-same-marks-for-a-raw-logarithm).

To use this direction in two genuine inputs, mix a fraction
$\varepsilon$ of each $\gamma_i$ into the same deterministic background.
Write $d,e$ for the resulting input and output differences. At each
point $h$ on their mixture segment write $H_h$ for the Poissonized
test with **unscaled** marks $D$. The first and second insertion
identities of the two stability proofs give
$$
 \frac{\langle e,d\rangle}{\lambda\|d\|^2}
       =\int_0^1\frac{H_h(2\lambda)}{g_0}\,dh .                      \tag{10}
$$
Indeed $d$ is $\varepsilon$ times the mark vector, the second mark
brings a second factor $\varepsilon$, and the two insertion factors
are $(2\lambda)^2$. The one-count ratio on this segment differs
from $g_1/g_0$ by at most $2\varepsilon$: that count is affine in the
background law and each ratio lies in $[-1,1]$.

Thus if the deterministic-background ratios tend to $\sigma=\pm1$
and $\varepsilon\to0$, (5) squeezes (10) to
$z=e^{2\lambda(\sigma-1)}$. This gives the norm ratio as well.
Indeed put $l=e^{-4\lambda}$ and $R=\langle e,d\rangle/(\lambda\|d\|^2)$.
Cauchy–Schwarz and the two-sided firm inequality give
$$
 R^2\le\frac{\|e\|^2}{\lambda^2\|d\|^2}\le(1+l)R-l .
$$
Both bounds agree at $R=l,1$.

### The two strings of marks

Fix $m\ge2$, put $x_i=a^{i+2}$, and use
$D=m^{-1}\sum_{i=0}^{m-1}\sigma^i D_i$. Each $D_i$ below is a
difference of probabilities; for a minus sign swap the two laws.
The averages are therefore legal and preserve calibration when
required. First let $a\downarrow0$ at fixed $m$. Write
$W(x,y)=x+y-xy$ for the compatibility of opposite arms.

**Prior.** Use $D_i=\delta_{x_{i+1}}-\delta_{x_i}$. For opposite
marks the empty-background kernel is
$$
 -\log W(x_i,x_j)=\min(i+2,j+2)\,|\log a|+O(1),
$$
since $W$ lies between the maximum and twice the maximum. Taking the
two first differences gives $|\log a|\,\mathbf1_{i=j}+O(1)$.
One old warning on the first arm sends $D_i$ to $D_{i+1}$ exactly.
Two marks on the same side give zero if the other side is empty.
If the old warning is on the other side, the survival is
$a+(1-a)xy$; its negative log differs from the constant $-\log a$
by at most $x_i x_j/a=o(1)$ on these supports. The constant cancels.

**Calibrated.** With prior survival $x_i$ use the signed posterior
law $D_i=\nu_{x_i}$, where
$\nu_x=x\delta_1+(1-x)\delta_0-\delta_x$.
The two laws have the same mean $x$. Define
$$
 B(x,y)=\ell(W(x,y))-(1-y)\ell(x)-(1-x)\ell(y).
$$
This is the pairing of $\nu_x,\nu_y$ on $\ell(W)$ by direct expansion.
The prior denominator log cancels by calibration. Thus the
opposite-side pairing is
$$
 B(x_i,x_j)/W(x_i,x_j)\ \longrightarrow\
          (\log 2)\,\mathbf1_{i=j}.
$$
Indeed the ratio equals the binary entropy at $x_i/(x_i+x_j)$
up to $o(1)$: replacing $W$ by $x_i+x_j$ and dropping the products
in the numerator costs $O_m(x_i x_j|\log a|)$ before division.

Multiplication of posterior survivals by $a$ sends
$\nu_x$ to $\nu_{ax}-x\nu_a$. The prior becomes $ax$. Thus the new
pairing is the shifted pairing minus $x_i B(a,x_j)/W(ax_i,x_j)$.
This error tends to zero because $B(a,x_j)=O_m(x_j|\log a|)$ and
$W(ax_i,x_j)\ge x_j$. If both marks are on the same side opposite
the old warning, subtract $\ell(a)$ before pairing the numerator.
On $[a,1]$ its derivative is bounded by $1+|\log a|$, and
$\int u\,d|\nu_x|(u)=2x$. After dividing by the prior survival,
the error is at most $4x_i x_j(1+|\log a|)/a=o(1)$.

**Count the overlaps.** In both cases opposite placements have
probability $1/2$. The empty-background inner sum has $m$ diagonal
matches, while either placement of the old warning leaves $m-1$
shifted matches, each with sign $\sigma$. Thus $g_0>0$ for small $a$
and $g_1/g_0\to\sigma(m-1)/m$. Now let $m\to\infty$ and dilute as in
(10). This proves (9). In particular the strict inequalities in §4
cannot be improved by a law-independent positive gap.

This sharpness argument is mathematical; (5), not the instantiation
or the extremizing families, is the Lean result.

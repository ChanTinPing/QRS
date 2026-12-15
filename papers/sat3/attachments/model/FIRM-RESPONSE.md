# Sharp upper response and stable inversion for two Poisson arms

The input and tilted output of a two-arm star can be read in the
**same** moment coordinates. The output need not have the input
prior, but it can itself be used as a fresh warning. This observation
and the reflection inequalities give a two-sided stability estimate
without any tail hypothesis.

## 1. Statement

A warning is a pair $(x,p)$ of prior and posterior rejection
probabilities, $0\le x<1$, $0\le p\le1$, with $E[p\mid x]=x$.
For a law $\gamma$, write
$$
 m_{s,t}(\gamma)=E[p^s x^t],\qquad
 \langle f,g\rangle=\sum_{s\ge2,\ t\ge0}\frac{f_{s,t}g_{s,t}}{s(s-1)} .
$$
Use two independent Poisson lists, **each** of mean $\lambda\ge0$,
with iid warnings. Write $a,b$ for the arm products of $1-x$ and
$A,B$ for the products of $1-p$. Put $w=a+b-ab,\ W=A+B-AB$.
The response $S_\lambda\gamma$ is the law of
$$
 \left(\frac{(1-a)b}{w},\frac{(1-A)B}{W}\right)
                  \quad\text{under weight }W/w .                 \tag{1}
$$
A zero posterior denominator has zero weight. Since $a,b>0$ almost
surely, $w>0$ and the prior output is strictly below one. Conditional on
the priors, $EW=w$ and $E[(1-A)B]=(1-a)b$. Thus (1) defines another
calibrated warning, whose prior depends only on the input prior.

**Theorem.** Let $\gamma_0,\gamma_1$ have the same prior and put
$$
 d=m(\gamma_1)-m(\gamma_0),\qquad
 e=m(S_\lambda\gamma_1)-m(S_\lambda\gamma_0).
$$
For $\lambda>0$ put $q=e^{-4\lambda}$. Then
$$
 \boxed{\quad \langle e-\lambda q d,\ \lambda d-e\rangle\ge0.\quad}       \tag{2}
$$
In particular,
$$
 \lambda q\|d\|\le\|e\|\le\lambda\|d\|,\qquad
 \|e\|^2\le\lambda\langle e,d\rangle .                              \tag{3}
$$
The norm bounds follow by expanding (2) and using Cauchy–Schwarz.
For the last inequality also use $\langle e,d\rangle\le\lambda\|d\|^2$.
It is equivalent to $\|2e/\lambda-d\|\le\|d\|$: the response divided
by $\lambda$ is firmly nonexpansive. Both constants $\lambda q,\lambda$ are
[sharp uniformly over priors](REFLECTED-BACKGROUND.md#5-optimal-constants-for-the-actual-two-arm-stars),
although each distinct pair admits a
[stricter estimate](REFLECTED-BACKGROUND.md#4-the-sharp-bound-from-one-count). At $\lambda=0$ both lists are empty and $e=0$.

Thus for fixed input prior and $\lambda>0$, the full joint law
in (1) determines the entire input warning law. Indeed equality of
outputs implies $d=0$. The missing moments of posterior order zero
and one are determined by the common prior and calibration.
Polynomials determine probability laws on the compact square.
The inverse bound in (3) is in this moment distance, not total
variation. It is not a claim about inferring the prior, observing
one scalar posterior alone or reconstructing a finite random graph.

The input is an entire warning law, not a single SAT site law; in
the latter parameterization the warning moments are squares of
the site moments. No fixed-point hypothesis is needed.

### Every same-prior difference has finite norm

Conditional Jensen and $p^s\le p$ give
$|d_{s,t}|\le E[(x-x^s)x^t]$. At fixed $x$ the majorant has
squared norm
$$
 \sum_{s,t}\frac{(x-x^s)^2x^{2t}}{s(s-1)}
 =\log(1+x)+\frac{1-x}{1+x}\log(1-x)\le\log 2 .                    \tag{4}
$$
Indeed use $f(v)=\sum_{s\ge2}v^s/[s(s-1)]=v+(1-v)\log(1-v)$;
the sum is $[x^2-2xf(x)+f(x^2)]/(1-x^2)$.
By Jensen and Tonelli, $\|d\|^2\le\log 2$, and likewise for $e$
since the output priors agree. This does not require either
uncentered array to have finite norm.

## 2. Use the output as the second mark

First suppose the input prior lies in $[0,a_*]$ with $a_*<1$.
All positive reciprocal moments of a prior arm then exist by the
Poisson generating function. This also holds for the complement of
the output prior, which is $a/w\ge a$. Thus the two output laws are
admissible as a pair of **fresh marks**, independently of the old star.
Their common prior need not equal the input prior.

Interpolate $\gamma_h=(1-h)\gamma_0+h\gamma_1$. Let $J$ be the
expected entropy $\ell(W/w)$, with $\ell(r)=r\log r$, $\ell(0)=0$.
For a signed direction $F$ given by a difference of two calibrated
warning laws with a common prior, denote its moment array by $f$.
A first mark $J_F(h)$ means an extra independent $F$ on a uniform
side, multiplied by $2\lambda$. It is an insertion, even if $F$
is not a feasible variation of the old law. The bilinear form
$H_{FG}(h)$ is the analogous two-mark insertion with factor
$(2\lambda)^2$. Extend both by linearity to combinations of these
marks. With $D=\gamma_1-\gamma_0$,
$$
 \begin{aligned}
 J_F(h)&=2\lambda\langle m(S_\lambda\gamma_h),f\rangle,\\
 J_F'(h)&=H_{DF}(h),\\
 2\lambda^2 q\|f\|^2&\le H_{FF}(h)\le2\lambda^2\|f\|^2 .            \tag{5}
 \end{aligned}
$$
For the first two identities see [reflection, §§1–3](../sign/REFLECTION.md):
marking on either side gives the same outgoing law by symmetry;
multiplication of likelihoods cancels the old entropy in a signed
insertion, leaving the edge pairing. A second Poisson mark
differentiates the first along the segment. Use the derivative
from within the segment at each endpoint.
The last line follows from
[fixed-count comparison (4)](REFLECTED-BACKGROUND.md#3-fixed-counts-positive-exponential-sums-with-a-uniform-error)
at $x=1-h,y=h$: the empty background pairs opposite sides only,
giving $\|f\|^2/2$, to be multiplied by $(2\lambda)^2$.

Choose the **fixed** second direction
$E=S_\lambda\gamma_1-S_\lambda\gamma_0$, with moment array $e$.
On the span of $D,E$ put
$$
 B(F,G)=\frac1{2\lambda^2}\int_0^1 H_{FG}(h)\,dh
                    - q\langle f,g\rangle .
$$
Then $0\le B(F,F)\le(1-q)\|f\|^2$ and by (5)
$B(D,F)=\langle e/\lambda-qd,f\rangle$. Take $F=E/\lambda-qD$
so that $f=e/\lambda-qd$. Positivity on $F-(1-q)D$ gives
$$
 0\le B(F-(1-q)D,F-(1-q)D)
 \le (1-q)\big[(1-q)\langle f,d\rangle-\|f\|^2\big],
$$
which is (2). This uses no density argument or operator extension.

## 3. Removing the cutoff

Replace $(x,p)$ on both sides by $(r x,r p)$, $0<r<1$. These
channels are still calibrated with the same prior. The input difference
is exactly $d^{(r)}_{s,t}=r^{s+t}d_{s,t}$, converging strongly to $d$.
By (4), $\|e^{(r)}\|^2\le\log 2$ uniformly.

For fixed counts and all input priors, couple the two scales by
the same reports. The original prior denominator $w$ is positive and
$w^{(r)}\ge w$. The tilted integrand in any output moment converges
pointwise, also at $W=0$ where it is bounded by $W^{(r)}/w^{(r)}$.
For these fixed priors it is bounded by $1/w$. After taking the
conditional expectation it is bounded by **one**, since the tilt
has conditional mean one at each scale. The two successive dominated
limits prove coordinatewise convergence $e^{(r)}_{s,t}\to e_{s,t}$
without integrating $1/w$ over the priors.

Finite-coordinate truncation gives $\|e\|^2\le\liminf\|e^{(r)}\|^2$.
The uniform norm bound and coordinatewise convergence give weak
convergence by approximating any test by finite arrays. Consequently
$\langle e^{(r)},d^{(r)}\rangle\to\langle e,d\rangle$. Use (2) in
the form
$\|e^{(r)}\|^2+\lambda^2q\|d^{(r)}\|^2
 \le\lambda(1+q)\langle e^{(r)},d^{(r)}\rangle$
to conclude.

## 4. Sharpness by dilution

Fix two distinct laws of the same bounded prior with $d\ne0$, for
instance the constant posterior and a binary posterior of mean $1/2$
at prior $1/2$. Dilute each law by using its warning with probability
$\varepsilon$ and a zero warning otherwise. The input difference
becomes $\varepsilon d$. The output difference is exactly that of the
original laws at per-arm intensity $\tau=\lambda\varepsilon$, by
Poisson thinning.

With precisely one warning on the first arm and none on the second,
the tilt is one and the output is the warning itself. With the arms
reversed, or both empty, the output is zero. Two or more warnings
have probability $O(\tau^2)$, and the tilt has conditional mean one
given counts. Thus the output difference divided by $\varepsilon$
converges coordinatewise to $\lambda d$. The Lipschitz bound gives
the upper norm bound $\lambda\|d\|$; the coordinate limit gives
the matching lower limit. Even the convergence in norm follows by
weak convergence and convergence of norms. Thus the upper Lipschitz constant and the coefficient in the
firm inequality of (3) are sharp.

**Scope.** This is a mathematical consequence of the two-mark
reflection bounds, not a Lean receipt. It is an inequality on
differences of moment arrays and does not assert contraction of
the unscaled update for $\lambda>1$ or convergence to a fixed point.

# An all-direction contraction at the uninformative split by a three-scale moment comparison

**Abstraction IV.** This continues [Null Spine](NULL-SPINE.md) (NS) and [Positive Spine](POSITIVE-SPINE.md) (PS). The test addresses the infinitesimal split of the scalar random 3-SAT law. The calculation does not assume independence between a star's output and its no-hit product. It removes that dependency by Poisson thinning and a signed change of scale.

## 1. Statement and inputs

Suppose $\pi$ is a stationary scalar law as in [Weak Split](WEAK-SPLIT.md), with $X\sim\pi$ and $m_i=E X^i$. Assume

* $6.40017\le\lambda=3\alpha/2\le6.40018$, $E(1-X)^{-1}\le5$;
* for each triple $[i,l_i,u_i]$ in the table **raw** in [verify_null.py](verify_null.py), $l_i\le 10^{10}m_i\le u_i$.

For the application, the 72 triples are exactly the rounded table from [South's companion verifier](../planting/verify_transverse.py) for the selected scalar zero. I reproduced that table using python-flint 0.9.0. Identification of the scalar fixed point and its input bounds is a separate dependency, not required for the implication here. Run this note's verifier with **python verify_null.py**, assertions enabled. It uses standard-library rational and integer arithmetic only; the floats in the output are diagnostic.

**Theorem.** With $h(x)=(1-x)^{-1}$ for $0\le x<1$, the operator of NS §1 satisfies
$$
                 S h(x)\le 0.974\, h(x).                         \tag{1}
$$
In particular at the null cut, for **every** admissible alternate posterior law $\beta$, the initial and once-updated moment directions of PS satisfy $\|h_1\|_m\le0.974\|h_0\|_m$. These norms are PS (1), not total variation. Thus the first-order split objective has strictly negative second variation in every nonzero straight direction out of the null cut. This does not establish a uniform nonlinear basin, global optimality, or the 3-SAT threshold.

To use this unbounded $h$ in NS, the initial call difference obeys $0\le H(dx,dr)\le\pi(dx)(1-r)\,dr$. Hence $h(x)^{1/4}h(r)^{3/4}$ is integrable under $H$ by the inverse moment bound. Hölder along the common path gives $\|H\mathcal K^d\|_{\rm mass}\le0.974^d\int h(x)^{1/4}h(r)^{3/4}\,dH$. Truncate only the initial direction at $x\le1-\delta$ to pair with the metric kernel as in NS §2. Its iterates need no truncation. Log convexity and then $\delta\downarrow0$ give the norm assertion.

## 2. From the Palm tilt to independent dilution

Let $A,D$ be the independent no-hit products, $U,V$ the two oriented messages in NS §3; $b\sim\pi$ is an independent sibling. Set $t=xb$, $w=(1-V)/(1-tV)$. From $1-U=V+A(1-V)$ and the derivatives of the two fractional maps,
$$
 \frac{S h(x)}{h(x)}
 =2\lambda(1-x)\,E_b\frac{b^2}{1-t}
 \left\{ E\frac{V(1-V)}{(1-tV)^2}+ E[A w^3]\right\}.              \tag{2}
$$
In fact the two derivatives are $b(1-U)(1-V)/(1-tV)^2$ and $-bV(1-V)/(1-tV)^2$, respectively. The first expectation inside braces uses just the scalar law $V\sim\pi$. For the second write $R=(1-D)/D$, independent of $A$. Then $V/(1-V)=AR$ and $w=1/(1+(1-t)AR)$.

A generic mark is $B=X_1 X_2$ from two independent priors. The product $A$ runs over factors $1-B$ from a Poisson list of intensity $\lambda\,dP_B$. Bias by $A/EA$, writing the resulting variable as $A^*$. This multiplies the intensity by $1-B$, by the Poisson product formula. An independent product $Z$ from the complementary intensity $\lambda B\,dP_B$ thus satisfies $A^* Z\stackrel{\rm law}=A$. Both are taken independent of $R$. In particular
$$
 EA=e^{-\lambda m_1^2}\le.308,\quad
 \mu=EZ=e^{-\lambda m_2^2}\in[.6330,.6332],\quad
 \nu=EZ^2=e^{-\lambda(2m_2^2-m_3^2)}\in[.5071,.5074].               \tag{3}
$$
The verifier checks (3) by alternating Taylor bounds of orders 20 and 21 from just the first three input intervals.

## 3. A reusable two-moment dilation lemma

For any $0\le Z\le1$ with the last two intervals in (3), put
$$
 (s,c_s)=(1,2.52),(1/2,-2.24),(1/4,.73),\qquad
 \psi(z)=\sum_s c_s(1+s z)^{-3}.
$$
Then
$$
             \boxed{(1+u)^{-3}\le E\,\psi(u Z)\quad(u\ge0).}       \tag{4}
$$

Here are the finite checks proving the continuum statement. In each univariate check, clearing positive denominators and checking nonnegative Bernstein coefficients on an interval $[L,H]$ means checking all coefficients after substitution $u=(L+Hz)/(1+z)$ and multiplication by $(1+z)^{\deg}$, subdividing if necessary.

* For $u\ge2.7$ one has the pointwise $\psi(z)\ge(1+\max(2.7,z))^{-3}$ for all $z\ge0$ (routine **inclarge**: Bernstein up to 2.7, shift by 2.7 afterwards). Take $z=uZ$.
* For $0\le u\le2.7$ set $f(d)=\psi(ud)$, $\tau=1/3$. The quadratic Hermite interpolant at $\tau,\tau,1$ is a lower bound on $[0,1]$. Indeed the error is $(d-\tau)^2(d-1)$ times the third divided difference at $\tau,\tau,1,d$. For each scale its divided difference without $c_s$ is
$$
  -(us)^3 \left(\prod_i q_i\right)
  \big((\sum_i q_i)^2+\sum_i q_i^2\big)/2,\qquad q_i=(1+us d_i)^{-1},
$$
where $d_i$ run over the four nodes. This follows by differentiating the reciprocal's divided difference twice in the constant denominator term. After removing $-u^3/2$, each unsigned factor is nonincreasing in both $u,d$. Routine **rem** verifies that the summed expression after removal is nonnegative on every rectangle of width $1/80$ in both variables by using its upper-right corner for positive terms and lower-left for negative ones. Its integer argument $s$ in **val** denotes the *reciprocal* scale.
* The interpolant's expectation is $(1-a)f(\tau)+b_0 f'(\tau)+a f(1)$, with $a=(\nu-2\tau\mu+\tau^2)/(1-\tau)^2$, $b_0=\mu-\tau-a(1-\tau)$. It is affine in the moments. At all four corners **incsmall** verifies by Bernstein that this exceeds or equals $(1+u)^{-3}$.

Apply (4) conditionally with $u=(1-t)A^*R$. Setting $W_s=sV/(1-(1-s)V)$ and restoring the original product law gives
$$
 E[A w^3]\le(EA)\sum_s c_s E\frac{(1-W_s)^3}{(1-t W_s)^3}.      \tag{5}
$$
The inequality is for the functions at each $t$, not a coefficientwise comparison. Its right side now uses only the scalar marginal and $EA$.

## 4. One series and the tail

Divide the braces on the right of (2), after applying (5), by $1-t$. The first series has coefficient at $t^j$ equal to
$$
       a_j=\sum_{k=1}^{j+1}m_k-(j+1)m_{j+2}.
$$
For each scale the corresponding coefficient without $EA$ or $c_s$ is the cumulative negative-binomial probability
$$
 B_j(s)=1-E\left[W_s^{j+1}
 \left(1+(j+1)(1-W_s)+\binom{j+2}{2}(1-W_s)^2\right)\right]\in[0,1].
$$
Use
$$
 E W_s^r=\sum_{n=r}^\infty\binom{n-1}{r-1}s^r(1-s)^{n-r}m_n.
$$
The weights sum to one (at $s=1$ only $n=r$ remains). For $j<68$, combine signed coefficients of the same $m_n$ through $n=180$, using the nearest retained moment bounds on each side by monotonicity. The remaining three tails at each scale are bounded **separately** using $0\le m_n\le m_{180}$ and their own missing weights. Clip each signed upper bound at $\max(c_s,0)$. Use $.308$ times the positive part of the summed upper bound for the product with $EA$. Multiply the resulting nonnegative upper bound including $a_j$ by the upper bound for $m_{j+2}=E_b b^{j+2}$. For $j\ge68$, use the common upper bound
$$
               (4+.308(2.52+.73))m_{70}
$$
since $\sum_{i\ge1}m_i\le4$. These bounds also justify termwise averaging for every $x<1$ by absolute domination. Round each bound upwards to units of $10^{-9}$ and call the resulting numbers $u_j$, with $u_{68}$ the common tail bound. Then (2) is bounded by
$$
 12.801\left((1-x)\sum_{j<68}u_jx^j+u_{68}x^{68}\right).
$$
The rational Bernstein upper bound on $[0,1]$ is below .979 even without subdivision. After three bisections it is below .974 (diagnostic display .9739712825737403), proving (1).

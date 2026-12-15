# The infinitesimal 3-SAT split as a one-sided thinning inequality

**3-SAT sign I.** This is the fixed-prior problem of [WS](../derivative/WEAK-SPLIT.md), not a new threshold claim. We turn its score into an exact comparison of two positive quadratic energies with a nonconstant input weight, and give a positive stochastic adjoint for its update. All channels are allowed, not just posterior fixed points. The norm identity itself does not prove the desired inequality.

## 1. Exact energy difference

Take $\lambda=3\alpha/2$, a stationary scalar prior $X\sim\pi$ on $[0,1)$ with $E(1-X)^{-1}<\infty$, and any posterior satisfying $E[P\mid X]=X$, $0\le P\le1$. Use the discrete measure
$$
             \int f=\sum_{s\ge2,\ t\ge0}\frac{f_{s,t}}{s(s-1)},
             \qquad\|f\|^2=\int f^2 .
$$
Put $c_{s,t}=E X^{t+1}$, $m_{s,t}=E P^s X^t$, $d=c-m$. Use a single side of the Poisson star, with independent site copies, and set
$$
 A=\prod_{i\le\operatorname{Pois}(\lambda)}(1-P_{i1}P_{i2}),\qquad
 a=\prod_i(1-X_{i1}X_{i2}),\qquad
 r_{s,t}=E(1-a)^t\left[(1-A)-(1-A)^s\right].
$$
In this formula the expectation applies to the whole product. In particular $E[A\mid\text{priors}]=a>0$. With $F_0$ the scalar score before splitting, the exact identity is
$$
 \boxed{\displaystyle
      \Phi(\gamma)-F_0=\|r\|^2-\frac{2\lambda}{3}\int(c+2m)d^2 .
 }                                                                  \tag{1}
$$
Only at the end is $F_0=0$ used to turn the right hand side into the absolute split score. It holds at the AV-selected scalar zero by the scalar input of [South XVI](../planting/TRANSVERSE.md). Full revelation then gives $d=r=0$, and no revelation gives equality at the other endpoint with generally nonzero energies.

**Proof.** Use $S(u)=-(1-u)\log(1-u)=\sum_{s\ge2}(u-u^s)/[s(s-1)]$. Let $B,b$ be an independent copy of $A,a$, $W=A+B-AB$ and $w=a+b-ab$. The edge compatibility is one minus a triple product. At full revelation the posterior compatibility is a bit. Thus the two entropy losses relative to full revelation in WS are respectively
$$
      E\frac{-W\log W}{w},\qquad
      E\frac{S(P_1P_2P_3)}{1-X_1X_2X_3}=\int(c^3-m^3).
$$
For the vertex use $W=1-(1-A)(1-B)$ and expand $1/w$ geometrically. With $b_{s,t}^*=E(1-a)^{t+1}$ this gives
$$
 E\frac{-W\log W}{w}=\int \big[(b^*)^2-(b^*-r)^2\big].
$$
The cross term has a simpler expression:
$$
          \int b^*r=E\frac{(1-b)(-A\log A)}{w}
                  =\lambda\int c(c^2-m^2).                         \tag{2}
$$
For the last equality, expand $-A\log A$ as a sum of the products over all other pairs times $S(P_{i1}P_{i2})$, valid also at zeros. Under Poisson marking, average these other posterior factors over their priors. Calling the unmarked scalar product $a_{\rm old}$, the remaining factor $(1-b)a_{\rm old}/w$ equals $X_3/(1-X_1X_2 X_3)$, with $X_3=(1-b)a_{\rm old}/(a_{\rm old}+b-a_{\rm old} b)$ an independent scalar prior by stationarity and sign symmetry. Expand the denominator and $S$ as before. All expansions above use nonnegative terms; finiteness follows from $\sum_t c_{2,t}<\infty$, (2) and $0\le r\le b^*$. Now subtract the vertex loss and add $2\alpha$ times the edge loss, and use $2\alpha=4\lambda/3$. This proves (1).

## 2. The positive thinning and its exact adjoint

For a function $f$ on the shape lattice extend it by zero when $s<2$ and let
$$
     (T f)_{s,t}=E f(\operatorname{Bin}(s,A),\operatorname{Bin}(t,a)),
$$
where the two thinnings are conditionally independent given the **same** list. Its row sums are at most one. Its adjoint in the displayed measure is a stochastic kernel. From $(i,j)$:

1. draw the list with density $A/a$ (mean one);
2. independently given it draw $s=i+\operatorname{NB}(i-1,A)$ and $t=j+\operatorname{NB}(j+1,a)$, counting failures before the indicated number of successes;
3. evaluate $f(s,t)$.

Indeed multiplying the binomial coefficients by $i(i-1)/[s(s-1)]$ produces $\binom{s-2}{i-2}\binom tj$; extracting $A/a$ leaves the two negative-binomial masses. Lists with $A=0$ never enter the adjoint. In particular $T$ is an $L^2$ contraction by Jensen and column conservation.

Write $d_{\rm out}$ for the array after the tilted WS update. Then
$$
                             d_{\rm out}=T^*r .                    \tag{3}
$$
In the adjoint expectation above evaluate $r$ using a fresh independent $B,b$. The probability generating functions give the integrand
$$
 \frac A w \left(\frac{a(1-b)}w\right)^j
       \left[(1-B)-(1-B)^i\left(\frac A W\right)^{i-1}\right].
$$
This is exactly $W/w$ times the indicated moment deficit at posterior $A(1-B)/W$ and prior $a(1-b)/w$. Zero $W$ contributes zero.

## 3. Expressing the entire output by one average thinning

Let $T_u$ be the same construction except that each **pair** with prior product $z=X_1X_2$ independently uses the ordinary posterior product $Z=P_1P_2$ with probability $u$, and a fresh Bernoulli bit of mean $z$ with probability $1-u$, leaving its prior unchanged. This interpolates warning laws, not the site law. Put $\bar T=\int_0^1 T_u\,du$. Then
$$
           r=\lambda\bar T\big((c+m)d\big),\qquad
           d_{\rm out}=\lambda T^*\bar T\big((c+m)d\big).           \tag{4}
$$
To see this differentiate the one-side deficit under the pair mixture. Mark one pair, letting $A,a$ now denote the old products. Insert the report $Z$ into the hit probability $1-A+AZ$. For $f_s(z)=z-z^s$ one has
$$
 f_s(1-A+AZ)-(1-Z)f_s(1-A)=
       \sum_{i=2}^s\binom si A^i(1-A)^{s-i} f_i(Z).
$$
After conditioning on the priors the subtracted term has the same mean as the new deficit for a Bernoulli report. Expand $(1-a+az)^t$ similarly and average: $E z^j f_i(Z)=c_{i,j}^2-m_{i,j}^2$. The old counts retain their Poisson law, giving the factor $\lambda$. The initial deficit at $u=0$ vanishes. Differentiation coordinatewise is justified by the finite expected count. The same argument for a differentiable straight segment of site laws with fixed priors gives $\dot r=2\lambda T(m\dot d)$.

Thus the concrete sign needed at the scalar zero is
$$
 \lambda\|\bar T((c+m)d)\|^2
                  \ \le\ \frac23\int(c+2m)d^2.                      \tag{5}
$$
At a stationary channel the second equation of (4) gives an additional positive-kernel constraint. Plain contraction $\|\bar T\|\le1$ is too coarse at the largest coordinates. Notice that the exact input weight in (5) varies with the posterior, and that $T$ and $\bar T$ need not coincide.

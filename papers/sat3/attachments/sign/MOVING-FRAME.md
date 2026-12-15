# A positive outer semigroup and a crossing bound at the moving posterior

**3-SAT sign XIII.** Keep the scalar law, zero and moment inputs of [XII](NULL-CERTIFICATE.md), and the posterior problem of [I](ONE-SIDED.md). Write $X$ for the prior, $0\le P\le1$ for its posterior with $E[P\mid X]=X$, and
$$
 z=XX',\quad Z=PP',\quad \kappa=2\lambda E\frac{\sqrt{1-Z}-(1-Z)}{\sqrt{1-z}},
 \quad c=c_{t+1}=EX^{t+1},\quad m=EP^sX^t,\quad d=c-m
$$
using independent copies. We prove for **stationary** channels:
$$
 \boxed{\quad EP^2\ge .368,\quad\kappa\le .65
    \quad\Longrightarrow\quad
 \frac{\Phi}{\lambda}\le -.0005
       \sum_{s\ge2,t\ge0}\frac{c d^2}{s(s-1)}.\quad}                    \tag{1}
$$
The right side is negative unless $P$ is binary. This increases the range of [North V](../estimates/MIXED-SQUARE.md) at high second moment; it does not control channels with $\kappa>.65$. Run **python verify_moving.py** ([file](verify_moving.py)) with assertions on Python 3.9+, no packages.

## 1. A real-frame estimate with no factor of two

Write $\int_\ell$ for the sum with weights $1/[s(s-1)]$ and use the two spectral measures and transform $\mathcal V$ of [III](TWO-MELLIN.md), with $\mathcal U=\sqrt2\Re\mathcal V$. We claim for any real lattice vector $h$, when $\kappa\le .65$,
$$
        2\lambda\int w_\gamma(\mathcal U h)^2
                \le 1.94\int_\ell h^2/c .                             \tag{2}
$$
Here $w_\gamma=\exp(2\lambda(\Re M-1))$, where
$M=E[(1-z)^{(k-1)/2+i\eta}(1-Z)^{(j+1)/2+i\xi}]$.
The estimate does not require stationarity. Put $a=1-z$ and
$$
 D=\frac{E[\sqrt{1-Z}\mid z]-a}{\sqrt a},\qquad
 H_k=\exp\{2\lambda(Ea^{(k+1)/2}-1)\}.
$$
Jensen gives $0\le D\le1-\sqrt a$ and $2\lambda ED=\kappa$. Taking moduli yields
$$
 w_\gamma\le H_k e^{2\lambda E a^{k/2}D}
 \le H_k e^{.65}
 \begin{cases}1&k=0,\\ e^{-.033}& k\ge1.\end{cases}                  \tag{3}
$$
Indeed for $k\ge1$ the loss is at least $2\lambda ED^2\ge\kappa^2/(2\lambda)$, and $\kappa-\kappa^2/(2\lambda)$ increases up to $.65$ on our range. The new weight is independent of **all inner frequencies**. Therefore in its integral the real square equals the modulus square, by III's zero unconjugated Gram at fixed outer frequencies. This substitution is only after majorization, not in the original weight.

At outer mode $k$, integrating the outer frequency gives a positive semidefinite matrix $M_k$ on $t$ with generating series
$$
 \sum_{i,j\ge0}M_k[i,j]p^i q^j
     =\frac{(1-p)^k(1-q)^k}{(2-p-q)^{k+1}}.
$$
This is III §1 at priors $1-p,1-q$. The inner conjugated Gram is the identity on the weighted $s$ space, so the contribution is the sum over $s$ of the forms in $h_{s,\cdot}$ with their lattice weights. These identities first hold for linear combinations of the elementary vectors, whose span is dense by uniqueness of power series; since $\sum M_k=I$ in forms the extension is bounded.

We majorize $H_k$ for all $k$ by $\sum_i p_i r_i^k$ with nonnegative weights, $0\le r_i\le1$. Despite possible negative entries in $M_k$, the matrix
$$
 J_r=\sum_{k\ge0}r^k M_k,\qquad
 \sum_{i,j\ge0}J_r[i,j]p^i q^j=\frac1{2-r-(1-r)(p+q)-rpq}
$$
is **entrywise nonnegative**, symmetric and stochastic. Its row $i$ has generating function $(1-r+rq)^i/(2-r-(1-r)q)^{i+1}$. Each row is obtained from its predecessor by adding a nonnegative integer with pgf $(1-r+rq)/(2-r-(1-r)q)$, hence $J_r$ preserves nonincreasing sequences. Equivalently $J_r$ is a time slice of a semigroup: composing $J_r,J_{r'}$ adds the parameters $1-r,1-r'$ in the row formula (the same row formula gives a pgf also for larger times, by expanding the ratio).

Since $e^{-.033}<.96754$, we can bound the form in (3), after removing $e^{.65}$, by
$$
            J=\sum_i p_i(.96754 J_{r_i}+.03246 J_0).
$$
The checker certifies with a positive decreasing vector $v$ constant from index 9 on that
$$
             2\lambda c_{t+1}(Jv)_t\le1.010532\,v_t
$$
for $0\le t\le9$; it extends to $t>9$ by monotonicity. The symmetric Schur test with vector $v/\sqrt c$ on $2\lambda\sqrt c J\sqrt c$, and $1.010532\,e^{.65}<1.94$, prove (2).

**Arithmetic.** The checker takes the first 36 moment boxes of XII. For $k=0,\ldots,14$, expand $(1-z)^{(k+1)/2}$ through degree 35. The rest has a common sign, so its upper contribution is at most the positive part of the sum of the remaining coefficients at 1, times $z^{36}$. Use $E z^i=c_i^2$ and the upper exponential Taylor polynomial of degree 76 at the negative argument. The atom $r_i=1$ alone majorizes $H_{14}$ and hence the entire remaining tail. The matrix check only needs a ten by ten square since the row sum is known.

## 2. A crossing argument for the shape of the deficit

For each $t$ separately set $D_n=d_{n+1,t}/c_{t+1}$ and $U_j=\sum_{n\ge1}D_n^j/[n(n+1)]$. We prove
$$
                        U_4\le .83\,U_3.                             \tag{4}
$$
Indeed $1-D_n$ is a moment of $P$ under size bias by $PX^t/c_{t+1}$, hence $-\log(1-D_n)$ is increasing and concave for real $n\ge0$, zero at zero. Moreover $D_1\le .23$: for $t=0,1$ use $(c_1-EP^2)/c_{t+1}$, and for $t\ge2$ use conditional Jensen and $1-c_{t+2}/c_{t+1}\le1-c_4/c_3$.

For $\rho=.83$, the function $g(y)=y^3(\rho-y)$ increases until $y=3\rho/4$, then decreases. If $D_n$ never attains $3\rho/4$ then (4) is immediate. Otherwise choose a real $n_*>1$ where it attains this value and set $p=(1-D_{n_*})^{1/n_*}\ge1-D_1\ge.77$. Concavity gives $D_n\ge1-p^n$ below $n_*$ and the reverse above. Thus $g(D_n)\ge g(1-p^n)$ on **both** sides. It suffices to check (4) for the one-parameter sequence $1-p^n$.

Write $U_j(p)$ for the corresponding sum. For $.77\le p\le.997$ use monotonicity at the two ends of each interval and the exact formula
$$
 U_j(p)=\sum_{i=1}^j(-1)^i\binom ji
               \frac{(1-p^i)\log(1-p^i)}{p^i}.
$$
The checker covers 4342 intervals in $1-p$, comparing the upper fourth sum to the lower third sum. It extracts powers of two and uses $2\operatorname{atanh}((x-1)/(x+1))$ for $1\le x\le2$. With unit $10^{-21}$ every intermediate power is rounded down with error at most $1+1/9+\cdots=9/8$ units; for 24 terms the total error including the factor 2 and the discarded series $2\sum_{j\ge24}3^{-2j-1}/(2j+1)$ is below 1000 units.

For $.997\le p<1$ put $u=-\log p<.0031$, $f_j(y)=(1-e^{-y})^j$. Summation by parts gives
$$
 U_j(p)/u=\int_0^\infty\frac{f'_j(y)}{u\lceil y/u\rceil}\,dy
    \le I_j=\int_0^\infty\frac{f'_j(y)}y\,dy.
$$
The third sum divided by $u$ is at least $I_3-4u$, since $\int f'_3/y^2\le4$ by splitting at 1. Integrating exponential differences gives $I_3=3(2\log2-\log3)$ and $I_4=4(5\log2-3\log3)$, which suffice. The case $p=1$ is immediate.

## 3. Apply the negative square

Use [North V](../estimates/MIXED-SQUARE.md) (2)–(3), (7)–(8) and its full-end bound with $q=.9036$. For
$$
       a=.06714,\quad b=.570545,\quad r=.11878,\quad
       \theta=.75,\quad\eta=.11644
$$
we have $\theta q+\eta(1.94)<q$ and
$$
 e^x-1-x\le a x^2+b x(e^x-1)
             -r\frac{(e^x-1)^2}{\theta+\eta e^x}\qquad(x\in\mathbb R).
$$
As in North V, clear the positive denominator, substitute $x=-u$ and multiply by $e^{2u}$ on the negative side. All coefficients after order 16 are positive: on the negative side the quadratic multiplying $2^n$ is increasing and already exceeds $\theta(bn+1)/2^n$ at 17. After dividing by the square, the finite polynomial is certified on $[0,\infty)$ by homogenizing with $y=u/(1+u)$ and subdividing Bernstein coefficients at halves.

Consequently the signed energy [I (1)](ONE-SIDED.md) divided by $\lambda$ is at most
$$
 \sum_{t\ge0} c^3\left[
   (4aq+4b-4r/q-2)U_2+(4/3-4aq-2b)U_3+a q U_4\right].
$$
Here the stationarity assumption enters via the negative square in North V. Apply (4) and $0\le U_3\le U_2$; the two endpoint coefficients are both below $-.0005$. This proves (1).
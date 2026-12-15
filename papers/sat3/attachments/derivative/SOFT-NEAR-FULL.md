# A weak neighborhood without soft fixed points at the fully revealed endpoint

**Abstraction VII.** This solves the soft-near-one obstruction for the stationary **one-cut** problem of [Weak Split](WEAK-SPLIT.md). It does not assume optimality, a density for the posterior, or any uniform mass at a hard atom. The elementary device is to measure the unresolved bit through a square root: it cancels the tilt at the output, and simultaneous ambiguity of the two lists costs a product of two separate errors.

## 1. Statement

Use the selected scalar fixed law $\pi$ and notation of [South XVI](../planting/TRANSVERSE.md), with $\lambda=3\alpha_\star/2$. Let $(X,P)$ be **any** channel on $[0,1]^2$ with $X\sim\pi$, $E[P\mid X]=X$. Use the full nonlinear tilted update $(X',P')$ in WS (4). Put
$$
 e(t)=\sqrt{t(1-t)},\qquad a=E e(P),\qquad H=E h(X)e(P),\qquad H'=E h(X')e(P').
$$
For the explicit continuous weight $1\le h\le4$ in §2 we have
$$
                      \boxed{H'\le .97 H+1580 a^2.}               \tag{1}
$$
Consequently any stationary channel other than full revelation satisfies
$$
                  E e(P)\ge .03/1580,\qquad
                  E[P(1-P)]>3.6\cdot10^{-10}.                     \tag{2}
$$
Indeed $H\ge a$, and $a=0$ means a binary $P$, whose law given $X$ is prescribed. Apply Cauchy–Schwarz for the second inequality. If initially $H<.03/1580$, iteration converges to full revelation: $H$ decreases at least geometrically by (1) with ratio $.97+1580H_{\rm initial}<1$. Every weak limit then has a binary posterior. In particular the score of such a channel is at most the full-revelation score by the strict ascent and continuity of WS. The radius is conservative.

## 2. A bounded pointwise weight from the transverse test

For the old independent Poisson lists of scalar pairs let $A_0,D_0$ be their two no-hit products, $W_0=A_0+D_0-A_0D_0$, and put
$$
 U=(1-A_0)D_0/W_0,\qquad V=(1-D_0)A_0/W_0,\qquad C=A_0D_0/W_0.
$$
Take an independent $b\sim\pi$. Write the full-revelation kernel of [PS (6)](POSITIVE-SPINE.md) as
$$
 K f(x)=2\lambda E\frac{bC}{1-xbV} f\left(\frac{U+xbC}{1-xbV}\right).
$$
Let $v_n$ be the ten entries of South XVI §3 extended constantly after the tenth. Set $f(x)=\sum_{n\ge1}v_n x^{n-1}$, $h(x)=\min(f(x),4)$ with $h(1)=4$. Then
$$
                              K h\le .97 h.                        \tag{3}
$$

Here are both parts of the pointwise argument. First $Kf(x)\le .97 f(x)$ for $x<1$: $[x^{n-1}]Kf(x)=2\lambda c_n(T_1^*T_1 v)_n$ where $c_n=E X^n$. Indeed
$$
 K\big((1-z\,\cdot)^{-1}\big)(x)=
 2\lambda E\frac{b}{1+L+R-zL-xbR-zxb},\qquad
 L=A_0^{-1}-1,\quad R=D_0^{-1}-1.
$$
This is the bivariate generating kernel in South XVI §3, up to swapping the iid original lists. Nonnegative expansions justify all sums. Thus the comparison is the **row certificate** of XVI (7), not a pointwise inference from an operator norm.

Second, with $y=(U+xbC)/(1-xbV)$ we have
$$
 \frac{C}{1-xbV}\le\frac{C}{1-V}=A_0,\qquad
 \frac{C}{(1-xbV)(1-y)}=\frac{D_0}{1-xb}.
$$
Since $\sum_{n=1}^{10}(v_n-.036)=1.6273$, the selected moment bounds $c_1<.43$, $E(1-X)^{-1}\le5$, $EA_0=ED_0\le.308$ give
$$
 K f(x)\le 12.801\cdot.308\big[1.6273\cdot.43+.036\cdot4\big]
            <3.33<.97\cdot4.
$$
This includes $x=1$ by monotonicity. Since $K$ is positive, both bounds apply to $Kh$, giving (3). These scalar inputs and the row certificate are the only numerical dependencies. See also [IV](NULL-CERTIFICATE.md) for the moment table and the bound on $EA_0$.

## 3. Two-site error bookkeeping

For $u,v\in[0,1]$,
$$
 e(uv)\le v e(u)+u e(v)+e(u)e(v),\qquad
 e(uv)\le\sqrt v e(u)+\sqrt u e(v).
$$
For the first bound split $1-uv=v(1-u)+u(1-v)+(1-u)(1-v)$ under the square root. For the second use $1-uv\le(1-u)+(1-v)$. Thus for any finite list $r_i$,
$$
 e(\prod_i r_i)\le
 \sum_i e(r_i)\prod_{k\ne i}r_k+\sum_{i<k}e(r_i)e(r_k),
 \quad
 e(\prod_i r_i)\le\sum_i e(r_i)\sqrt{\prod_{k\ne i}r_k}.            \tag{4}
$$
The second follows by induction. For the first, append a factor and use $e(\prod_{i<n}r_i)\le\sum_{i<n} e(r_i)$ in its cross term.

Before tilting, let $Z_i=P_{i1}P_{i2}$, $z_i=X_{i1}X_{i2}$ be the posterior and prior products in each pair. Use independent copies of the joint law at distinct inputs. Write $A,D$ for the positive and negative list products of $1-Z_i$, and $A_0,D_0$ for those of $1-z_i$. Let $A_{-i}$ denote deletion of factor $i$, similarly for the other products. Now $W=A+D-AD$ and $P'=(1-A)D/W$ on live configurations. The exact cancellation is
$$
                  W e(P')=\sqrt{A(1-A)D}=e(A)\sqrt D,              \tag{5}
$$
including zeros by continuity. Expectations in $H'$ are hence ordinary pre-tilt expectations with multiplier $h(X')/W_0$ on the right side of (5). Here $X'=(1-A_0)D_0/W_0$. We bound (5) by $D e(A)+e(A)e(D)$ using $\sqrt D\le D+e(D)$.

**Linear term.** Apply the first inequality of (4) to $D e(A)$, and the first product inequality to $e(Z_i)$. Retain
$$
        D\sum_{i\in+} A_{-i}
        \big[P_{i2}e(P_{i1})+P_{i1}e(P_{i2})\big].
$$
Condition on all priors and the one marked input $P_{i1}$ in the first summand. The remaining factors average to $D_0 A_{0,-i}X_{i2}$. Inserting the marked pair with priors $x,b$ in the old star changes its prior weight to $W_{\rm old}(1-xbV_{\rm old})$ and the outgoing prior to $(U_{\rm old}+xbC_{\rm old})/(1-xbV_{\rm old})$. Poisson marking with the two symmetric terms therefore gives exactly $E[e(P)Kh(X)]$, bounded by $.97H$. This uses the same old tree in the prior quotient and the child label, not independent redraws.

**Two errors on one side.** The leftover terms of $D e(A)$ are at most
$$
 D\left(\sum_{i\in+} e(P_{i1})e(P_{i2})+
               \sum_{i<k\in+}e(Z_i)e(Z_k)\right).
$$
The negative list averages to $D_0\le W_0$ conditionally on its priors. Bound $h$ by 4. Each pair has $E e(Z)\le2\sqrt{c_1}\,a$ by the second product inequality and independence. Thus these errors contribute at most $4(\lambda+2\lambda^2 c_1)a^2$.

**Two opposite errors.** Use the second inequality of (4) on both sides in $e(A)e(D)$. For marked $i\in+$ and $k\in-$, average $\sqrt{A_{-i}D_{-k}}$ conditional on all priors and both marked pairs, getting at most $\sqrt{A_{0,-i}D_{0,-k}}$ by Jensen. Divide by $W_0\ge\sqrt{A_0D_0}$. The bound now separates into the product of one factor $e(Z)/\sqrt{1-z}$ for each marked pair. There is no independence hypothesis between a pair's own denominator and its posterior. Instead
$$
 E\frac{e(P_1P_2)}{\sqrt{1-X_1 X_2}}
 \le 2a\,E\frac{\sqrt P}{\sqrt{1-X}}
 \le 2a\sqrt{c_1 E(1-X)^{-1}}.
$$
The first inequality uses $1-X_1X_2\ge1-X_2$ on the term involving $e(P_1)$, and the other orientation for the second term. The second uses Cauchy–Schwarz. The contribution is at most $4\lambda^2\cdot4 c_1 E(1-X)^{-1} a^2$.

Finally $4[\lambda+2\lambda^2 c_1+4\lambda^2 c_1 E(1-X)^{-1}]<1580$ for $\lambda\le6.40018$, giving (1).

**Scope.** The exact square root in (5) is for the tilt exponent one of the first-order split. The selected scalar input must remain fixed under the scalar update. Extension to a general hierarchy requires control of intermediate tilted normalizations and does not follow by substituting a different level index.

# 3-SAT North V. Negative square quadrature and the two real-frame prices

Internal draft. Inputs: [North IV](FULL-ROWS.md), [Abstraction I–III](../sign/TWO-MELLIN.md) and their selected scalar law. We use the two Mellin coordinates of III; all references to I–III below are the sign series. The [small exact checker](verify_mixed.py) imports [the preceding row routine](verify_rows.py).

**Theorem.** Let $X$ have the stationary scalar law, $P\in[0,1]$ and $E[P\mid X]=X$. For two independent copies use $z=XX'$, $Z=PP'$, and put
$$
 \kappa=2\lambda E\frac{\sqrt{1-Z}-(1-Z)}{\sqrt{1-z}} .
$$
At any stationary posterior satisfying $\kappa\le .44$, the score obeys
$$
 \boxed{\quad
 \frac{\Phi-F_0}{\lambda}\le
 -.0005\sum_{s\ge2,t\ge0}\frac{c_{t+1}(c_{t+1}-m_{s,t})^2}{s(s-1)}.
 \quad}                                                           \tag{1}
$$
Here $m_{s,t}=EP^s X^t$, $c_j=EX^j$; $F_0=0$ at the scalar zero. In particular a nonfull stationary candidate with score at least $F_0$ must satisfy **$EP^2<.4245$**. No assumption on hard atoms or posterior regularity is used. This eliminates a neighborhood, not the whole intermediate range.

## 1. Polarized derivative

Write $\int_\ell$ for the lattice sum with weights $1/[s(s-1)]$, $c=c_{t+1}$, $m=m_{s,t}$, $d=c-m$ and $R=c^2-m^2$. For a posterior survival $A$ and prior survival $a$ the elementary lattice vector is
$$
 v(A,a)_{s,t}=[(1-A)-(1-A)^s](1-a)^t .
$$
Use III's complex isometry $\mathcal V$ and its real version $\mathcal U=\sqrt2\Re\mathcal V$:
$$
 \mathcal V v(A,a)=a^{(k-1)/2+i\eta}(A^{(j+1)/2+i\xi}-A).
$$
Integrals without a subscript use its product measure. The vectors span densely: orthogonality to all of them implies a convergent power series in $(1-A),(1-a)$ has all coefficients of degrees $s\ge2$ in its first variable zero. For the pair $(1-Z,1-z)$ let $C=\mathcal V R$, $M_F=E(1-z)^{(k+1)/2+i\eta}$ and $M=M_F+C$. Define
$$
 x=2\lambda\Re C,\qquad w_F=e^{2\lambda(\Re M_F-1)},\qquad
 w_\gamma=w_F e^x .
$$
The one-side deficit $r$ and thinning $T$ of I have
$$
 \mathcal V r=e^{\lambda(M_F-1)}(e^{\lambda C}-1),
 \qquad\mathcal V(Th)=e^{\lambda(M-1)}\mathcal V h.
$$
Indeed for a given list with products $(B,b)$ its thinning sends $v(A,a)$ to $v(AB,ab)-A v(B,b)$ by the binomial identity. The complex image acquires the factor $b^{(k-1)/2+i\eta}B^{(j+1)/2+i\xi}$. Average by Poisson multiplication and use density and boundedness.

Stationarity and I (3) give, for every real $h$ in lattice $L^2$,
$$
 \int_\ell d h=\langle r,Th\rangle
       =\frac1{\sqrt2}\int w_F(e^x-1)\mathcal U h.                 \tag{2}
$$
In fact the real part of the complex inner product has integrand
$w_F(e^x-e^{\lambda\overline C})\overline{\mathcal V h}$. Replace $e^{\lambda\overline C}$ by one by the **unconjugated** zero integral of III at each fixed outer coordinate. Powers $C^n$ pair to zero there by the product rule, first for finite combinations, then by integration or the product survival argument of III. The bounded $C$ and square-integrable transforms justify summing and taking limits. Thus
$$
 \int w_F x(e^x-1)=2\lambda\int_\ell R d,\qquad
 \|r\|^2=\int w_F(e^x-1-x).                                        \tag{3}
$$
The second identity is III (3).

## 2. What to bound at each end

We require two inequalities on the **real** frame:
$$
 \begin{split}
 2\lambda\int w_F(\mathcal U h)^2&\le q\int_\ell h^2/c,
                    \qquad q=.9036,\\
 2\lambda\int w_\gamma(\mathcal U h)^2&\le Q e^\kappa\int_\ell h^2/c,
                    \qquad Q=2(6.40018)\big[
     .267263\cdot .267+(.4292-.267263)\cdot .14162\big].
 \end{split}                                                       \tag{4}
$$
For the first inequality $w_F$ has no inner frequencies; the isotropy at fixed outer coordinates reduces it to the complex bound of IV. For the second one **cannot** simply replace the real square by the squared complex modulus at the moving end.

Here is a proof using the zeroth prior coordinate. Let $P_0$ denote the orthogonal projection onto $t=0$. For the multiplication and analysis operator $B=\sqrt{w_\gamma}\mathcal U$,
$$
 \|B\|^2\le .267 e^\kappa,\qquad
 \|B P_0\|^2\le (1-2c_1)e^\kappa.                                  \tag{5}
$$
For the first bound use $|M|\le E\sqrt{1-z}+\kappa/(2\lambda)$. The estimate $1-E\sqrt{1-z}\ge c_1^2/2+c_2^2/8+c_3^2/16>.1032$ gives the claimed constant.

For the second bound the transform on $P_0$ has **no outer coordinate**. Integrate $w_\gamma$ in the outer frequencies alone. For two independent whole lists of survival pairs $(A,a),(D,b)$ write the square modulus of the one-list characteristic expectation as an expectation over the lists. The outer conjugate kernel of III is $1/(a+b-ab)$. The remaining inner characters have product modulus at most $\sqrt{AD}$. Hence uniformly in the inner coordinates that outer integral is bounded by
$$
 E\frac{\sqrt{AD}}{a+b-ab}
   =\sum_{t\ge0}\left(E\sqrt A(1-a)^t\right)^2.                    \tag{6}
$$
Fubini holds since each outer character with its inner factor has conditional squared norm at most $A/(2a-a^2)$ before averaging, of expectation at most one. The prior-only thinning $J_y f(t)=E f(\operatorname{Bin}(t,y))$ has norm at most $y^{-1/2}$ on ordinary $\ell^2$, by row and column sums. These operators commute by multiplication of probabilities. Thus for
$$
 L_*=E\sqrt A\,J_a,\qquad L=E aJ_a
$$
the Poisson exponential gives
$$
 L_*=\exp\{\lambda E[(\sqrt{1-Z}-(1-Z))J_{1-z}]\}L .
$$
Indeed $E[(1-Z)J_{1-z}]=E[(1-z)J_{1-z}]$; the exponent has norm at most $\kappa/2$, and the two original one-mark operator expectations have norm at most one by conditional Jensen. Therefore (6), which is $\|L_* e_0\|^2$, is bounded by $e^\kappa \|Le_0\|^2=e^\kappa(1-2c_1)$ by IV (2). This proves (5). Finally
$$
 B\,\mathrm{diag}(c)\,B^*
 \preceq c_2 BB^*+(c_1-c_2) B P_0 B^* .
$$
Use (5) and the scalar intervals, noting $.267>.14162$, to get (4).

## 3. The negative square

With $a=.0644,\ b=.5795,\ r_* =.12454,\ \theta=.75,\ \eta=.1204$, the scalar inequality
$$
 e^x-1-x\le a x^2+b x(e^x-1)
              -r_*\frac{(e^x-1)^2}{\theta+\eta e^x}                \tag{7}
$$
holds on the entire real line. The arithmetic verification is given below. By (4), when $\kappa\le .44$, $\theta q+\eta Qe^\kappa<q$. Thus (2) applied to $h=cd$, followed by Cauchy–Schwarz, gives
$$
 \int w_F\frac{(e^x-1)^2}{\theta+\eta e^x}
           \ge \frac{4\lambda}{q}\int_\ell c d^2.                  \tag{8}
$$
Using (3), (4) with $h=R$, and (7)–(8) in I (1) yields
$$
 \frac{\Phi-F_0}{\lambda}
 \le\int_\ell c d^2
    \left[a q y^2+2 b y-\frac{4r_*}{q}-2+\frac43(2-y)\right],
 \quad y=2-d/c .
$$
This convex bracket is below $-.0005$ at both $1$ and $2$, proving (1). More generally the same argument works with **any** second price $\tilde q$ on the real frame in (4) with $\theta q+\eta\tilde q\le q$, including just a bound on the gradient test $h=cd$.

## 4. Reproducible arithmetic

Run **python verify_mixed.py** with assertions enabled. For (7) multiply right minus left by the positive denominator to obtain
$$
 \theta P(x)-r_*+
 [\eta P(x)+\theta(bx-1)+2r_*]e^x+
 [\eta(bx-1)-r_*]e^{2x},
 \qquad P(x)=a x^2+(1-b)x+1 .
$$
For $x\ge0$ take the Taylor series as is; on the negative side first substitute $x=-u$ and multiply by $e^{2u}$. Constant and linear terms vanish. The code gives $n!$ times each coefficient from $n=2$ on. All coefficients with $n\ge13$ are positive on both sides. On the negative side the leading quadratic in the $2^n$ term is already increasing and exceeds $\theta(bn+1)/2^n$ at 13, while the other $\eta$ bracket is positive. Divide the partial sum through degree 12 by the square of the argument, substitute $u=y/(1-y)$ and clear $(1-y)^{10}$ to verify positivity by IV's Bernstein routine. Each side uses ten leaves.

For the last implication of the theorem, condition on the prior product $z$, size-bias by $Z$ and use concavity of $\sqrt t/(1+\sqrt t)$:
$$
 E[\sqrt{1-Z}-(1-Z)\mid z]\le z\,\frac{v}{1+v},\qquad
 v=\sqrt{1-E[Z^2\mid z]/z}\le\sqrt{1-z}.
$$
Use zero contribution at $z=0$. Put $u=\sqrt{1-z},\,w=v/u$. On the whole square the checker proves
$$
 \frac{w}{1+uw}\le 3.4\,u^2 w^2 + P_6(1-u^2),
$$
where $10^6P_6$ has ascending coefficients
$69553,-243923,3088524,-14204320,33335572,-37653423,16608820$.
After clearing the denominator the check uses 36 leaves. Multiply by $z$ and average, so the upper bound on $\kappa/(2\lambda)$ is $3.4(c_1^2-(EP^2)^2)+E zP_6(z)$. With $EP^2\ge .4245$ the first seven scalar boxes give $\kappa<.436652<.44$. This proves the claimed endpoint exclusion.

**Scope.** The small signed term in (7) matters: a positive two-price tangent alone does not yield (8). This calculation leaves the rest of the soft-channel region open.
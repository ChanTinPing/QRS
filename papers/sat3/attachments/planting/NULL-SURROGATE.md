# XXVII. A finite-arm surrogate and two explicit tail gates at the null end

**South, internal draft.** Continue [XXVI](ONE-CHANNEL.md) at the selected scalar zero, with the scalar inputs and 72 moment intervals of [XVI](TRANSVERSE.md). This is an operator reduction, not a sign certificate over the remaining channels. The numerical claims of this note concern the surrogate error only. They are reproduced by [verify_null_arm.py](verify_null_arm.py), Python 3 with python-flint 0.9.0 and assertions on. The separate exploratory file probe_null.py is **not** used.

## 1. The fixed kernel that needs to be paid for

Let $\lambda=3\alpha_\star/2$, $c_i=E X^i$, $n=c_{s+t}$, $m=EP^sX^t$, $Y=m^2-n^2$. The lattice here is $s\ge2,t\ge0$, with integral and Hilbert norm of mass $1/[s(s-1)]$ per coordinate. Write $N$ for the no-information input $P=X$. In this note $K_N$ is the derivative in **squared** moments at $N$, divided by $\lambda$.

For any real $k$ put $F(k)=\int_0^1 e^{ku}\,du$, $G(k)=\int_0^1(1-u)e^{ku}\,du$, $b=G'(k)/F'(k)$, $a=G(k)-bF(k)$. At any stationary channel of XXVI,
$$
 \frac{\Phi}{2\lambda}\ \le\
 \lambda a\langle Y,K_NY\rangle
 -\int\big[(1/3-b)n+(2/3-b)m\big](m-n)^2.                         \tag{1}
$$
This is the reverse of the full-end tangent in [Abstraction sign II](../sign/STATIONARY-GAP.md), with the null-end kernel including its **nonconjugate** term. To recall the argument, mix entire pair warning laws along their segment from no information to the given channel. The vertex excess after subtracting its tangent is $g(1)$ with $g(0)=g'(0)=0$, $g'(1)=2\lambda\langle Y,m-n\rangle$, $g''(0)=2\lambda^2\langle Y,K_NY\rangle$ and $g''$ a positive mixture of exponentials. The first derivative assertion uses stationarity at both ends. The remaining term in the score is $-(2\lambda/3)\int (n+2m)(m-n)^2$. Equivalently use the same exponential Bregman formula as [Abstraction sign III](../sign/TWO-MELLIN.md) §1, but centered at the null law. Integrate $G\le a+bF$ from sign II. Collecting the $g'(1)$ term gives (1).

Here is an explicit convention for that spectral formula. Given the scalar one-arm survival
$$
     L=\prod_{\operatorname{Pois}(\lambda)}(1-X_iX_i'),
     \qquad S_L=E L^{(j+k')/2+i(\xi+\eta)},
$$
use $j,k'\ge0$, $\xi,\eta\in\mathbb R$ and the product measure of sign III (1). Let $\mathcal V$ be the complex isometry there, sending $[(1-A)-(1-A)^s](1-a_0)^t$ to $a_0^{(k'-1)/2+i\eta}(A^{(j+1)/2+i\xi}-A)$. These vectors span densely: first fix the second argument and compare coefficients of powers in the first hit probability, then use totality of geometric sequences. One has
$$
 \langle y,K_L y\rangle=2\int |S_L|^2(\Re\mathcal V y)^2\,d\omega,
 \qquad K_N=K_L.                                                    \tag{2}
$$
We allow any substitute law of $L\in(0,1]$ in this definition, without asserting it is a fixed point. In particular $0\preceq K_L\preceq I$. Denote by $T_L$ simultaneous independent binomial thinning of $s,t$ with the **same** retention $L$, killing if the first count is less than two. This is a contraction as in sign I. Its complex multiplier is $S_L$: on the defining vectors it amounts to subtracting the survival-$L$ baseline times $A$, after multiplying both survivals by $L$. By Cauchy–Schwarz,
$$
 |\langle y,(K_L-K_{L'})y\rangle|
 \le 2\sqrt2\,\|y\|\,\|(T_L-T_{L'})y\|.                              \tag{3}
$$
Indeed $||S_L|^2-|S_{L'}|^2|\le2|S_L-S_{L'}|$, and the squared real transform integrates to half the squared norm.

## 2. A channel-uniform substitution, only in the direction needed

Let $\zeta,\zeta'$ be any two hit laws on $[0,1)$, $\delta_h=E\zeta^h-E(\zeta')^h$ for $h\ge0$, including $\delta_0=0$. Write $Z=P_1P_2,\ z=X_1 X_2$ from the actual channel. Then
$$
 \|(T_{1-\zeta}-T_{1-\zeta'})Y\|
                \le 2\sqrt{E(1-z)^{-1}}\,\|\delta\|_{\ell^2}.         \tag{4}
$$
In fact the thinned first monomial uses $E[(Z+(1-Z)\zeta)^s(z+(1-z)\zeta)^t]$, and similarly with $Z$ replaced by $z$ for the second. The killed first counts zero and one cancel by the conditional mean. Subtraction between the two laws therefore reads $\delta$ at the sum of independent counts $\operatorname{Bin}(s,1-Z)+\operatorname{Bin}(t,1-z)$, with an analogous second expectation. For either one apply Jensen, sum over $t$ first using column mass $1/(1-z)$ of the second thinning, and sum the $s$ weights to one. No stochastic domination in the prior channel is needed.

Use the 29-atom law $X^\circ$ specified in **pxraw** and let $L^\circ$ be its compound Poisson arm with unchanged $\lambda$. Let $L^\sharp$ be the 62-atom law **armraw**. The verifier proves
$$
 \begin{split}
 E(1-z)^{-1}&<1.41,\\
 \Big(\sum_{h\ge1}[c_h^2-(E(X^\circ)^h)^2]^2\Big)^{1/2}&<9.9\cdot10^{-7},\\
 \Big(\sum_{h\ge1}[E(1-L^\circ)^h-E(1-L^\sharp)^h]^2\Big)^{1/2}
          &<8.3\cdot10^{-8}.
 \end{split}                                                       \tag{5}
$$
In expressions such as $E(X^\circ)^h$ the power is taken before expectation. Apply (4) first to the individual pair, at Poisson cost $\lambda$: the thinnings commute, so the telescoping difference of their $r$th powers acting on $Y$ is bounded by $r$ times the single difference on $Y$. Apply (4) once more to the whole proxy arm. The script checks the combined result
$$
     \|(T_L-T_{L^\sharp})Y\|<1.52\cdot10^{-5}.                        \tag{6}
$$
These are additive bounds, not operator-norm approximations on all possible input functions. In particular one should not use (6) for a local stability statement as $Y\to0$.

For the first two checks of (5), the six-node interpolation remainder after index $m$ uses $|\partial_x^6 E X^x|\le c_r (6/(e(m-r)))^6$ for $x\ge m$, $r\le m/4$. The true tail beyond $H=1593$ uses $\sum c_i\le4$ from XVI. Bound the squared difference of two nonnegative numbers by the sum of their squares; each tail of fourth powers costs its first-index upper bound cubed times the unused first-power mass. The proxy has an elementary geometric tail.

For the last check use the outer isometry alone: the square in (5) is the sum, over $j\ge0$, of integrals against
$$
 \frac{|\Gamma((j+1)/2+i\xi)|^2}{2\pi j!}\,d\xi
$$
of the squared absolute difference between $E (L^\circ)^{(j-1)/2+i\xi}$ and $E (L^\sharp)^{(j-1)/2+i\xi}$. The former is a Poisson exponential over the 29-atom input. Both inverse first moments are checked below 12, so every squared difference is at most 48. The code uses spacing $1/D$, $D=14$, $j\le K=52$, $|\xi|\le25$.

* At every $j$ the Fourier transform of the gamma density is $[2\cosh(u/2)]^{-j-1}$ by the beta integral. For two fixed survivals $x,y$, a translated term of period $2\pi D$ in the full sampled sum is therefore $(xy)^j/(x e^{\ell\pi D}+y e^{-\ell\pi D})^{j+1}$, up to reversing $\ell$. For $\ell>0$ the sum over all $j$ is at most $1/[x(e^{\ell\pi D}-1)]$; swap for negative $\ell$. This applies as an upper bound also for the partial sum through $K$. Expand the signed square into four terms. Poisson summation gives total alias cost at most $96/(e^{\pi D}-2)$. Integrate or sum absolute bounds before using the signed laws.
* The omitted continuous $j$ tail is at most $48\cdot 2^{-K-1}$. For the sampled frequency tail shift the inverse Fourier contour by $\pi/2$ in the decaying direction. Since $|2\cosh((u+i\pi/2)/2)|^2=2\cosh u$, the sum of absolute densities is at most $e^{-\pi|\xi|/2}/(\sqrt2-1)$: bound the first term by $e^{-|u|/2}$ (integral four), and the remaining geometric sum by $(1-1/\sqrt2)^{-1}(2\cosh u)^{-1}$, with $\int(2\cosh u)^{-1}du=\pi/2$. Both tails cost at most $48\cdot2(1+2/\pi)e^{-25\pi/2}$ after lattice summation. The finite gamma values are evaluated by the base cases $j=0,1$ and the two-step recurrence.

My run returned primitive error upper $9.801\cdot10^{-7}$, arm error upper $8.213\cdot10^{-8}$, combined upper $1.510\cdot10^{-5}$.

## 3. Direct matrix for the surrogate, without a new scalar fixed point

Draw independent copies $A,B$ of any arm in (2). Write $W=A+B-AB$, $U=(1-A)B/W$, $V=(1-B)A/W$, $C=AB/W$. Put
$$
    g_+(z)=(U+Cz)/(1-Vz),\qquad g_-(z)=V(1-z)/(1-Vz).
$$
Then $K_L=K^++K^-$ with the following two matrices, in the original **unnormalized** coordinates:
$$
 K^\pm_{s,t;i,j}
 =E\left([z^i](1-Vz)g_\pm(z)^s\right)
     \left([w^j]g_\pm(w)^t/(1-Vw)\right).                            \tag{7}
$$
The expectation applies to the product. In particular the positive-sign branch has entrywise nonnegative coefficients. In the orthonormal basis multiply entries by $\sqrt{i(i-1)/(s(s-1))}$.

To check (7), work first on the generating vectors with entries $(p^s-p)x^t$, i.e. the signed posterior at $p$ minus its endpoint chord, with the prior coordinate $x$ fixed. In (2) expand twice the product of real parts into conjugated and unconjugated terms. Subtract endpoint chords in each posterior argument. For the conjugated term, the inner Gram of sign III (2) at $A(1-p), B(1-q)$ and outer Gram at $A(1-x), B(1-y)$ give, after chord subtraction,
$$
 \frac{H(1-Up-Vq-Cpq)}{1-Ux-Vy-Cxy},\qquad H(s)=s\log s.
$$
Terms depending affinely on either posterior argument disappear. For the unconjugated term the survival arguments in the two Grams are $A(1-p)(1-q),B$ and $A(1-x)(1-y),B$: this follows by adding the two frequency phases on the first side. The result is
$$
 \frac{H(1-V(p+q-pq))}{1-V(x+y-xy)}
$$
with the same chord convention. More explicitly, before centering the regularized inner Gram $D(u,v)$ in sign III equals $H(u+v-uv)$ plus terms affine in at least one argument in the conjugated case. In the unconjugated case the extra $u\log u$ at $u=A(1-p)(1-q)$ also vanishes under the double chord operation. This follows directly by adding the three regularized expressions of sign III. The pole term at $j=1$ cancels before integration. In each ratio take the coefficient with indices $s,t$ in $p,x$ first and then $i,j$ in $q,y$ to get (7), using the factor $1/[s(s-1)]$ from $H(1-z)$. For the finite substitute the argument uses only finitely many positive $A,B$ and analytic expansions near the origin. The same identity holds for general laws by bounded approximation or by the contraction below.

## 4. Two separate ways to pay for the tails

For the minus branch and the projection $P_{\ge N}$ onto $s+t\ge N$,
$$
              \|K^-P_{\ge N}\|\le E(2V/(1+V))^N.                    \tag{8}
$$
To see this, encode $y$ by $f(z,w)=\sum y_{s,t}z^s w^t/[s(s-1)]$. After differentiating twice in $z$, the norm is the product of the disk measure $(1-|z|^2)dA(z)/\pi$ and Hardy boundary measure in $w$. By (7) the adjoint on $f$ substitutes $g$ in both arguments, multiplying by $(1-Vz)/(1-Vw)$ and dropping the first two $z$ coefficients. After the two derivatives the prefactor is $(1-Vz)g'(z)^2/(1-Vw)$. For $g=g_-$ write $g(z)=r(1-\varphi(z))/2$, $r=2V/(1+V)$, $\varphi(z)=(z-V)/(1-Vz)$. The prefactor equals $(r/2)^2$ times the isometric change-of-variable weight
$(1-V^2)^2/[(1-Vz)^3(1-Vw)]$. The substitution $z\mapsto(1-z)/2$ on the weighted disk has squared norm at most eight by area change and $1-|1-2z|^2\le2(1-|z|^2)$ on its image. On Hardy space it has squared norm at most two by binomial rows and column sums. The dilation by $r$ on a term of total original index $n$ costs $r^{n-2}$ after differentiation. Thus the bound on the indicated adjoint input follows. Both signs are individually self-adjoint after averaging, by the two symmetric generating forms above (swap $A,B$ for the plus branch). This proves (8); the plus branch is also bounded as the conjugated Gram, namely $T_L^*T_L$.

For the plus branch take weights $v_{s,t}=\beta_t>0$ depending only on $t$, bounded and bounded away from zero. On a low finite rectangle $I$ write $J=I^c$. Then
$$
 \langle y,K^+y\rangle\le\langle y_I,K^+y_I\rangle+
      \int_I \frac{K^+(1_Jv)}{v}\,y^2
       +\int_J \frac{K^+v}{v}\,y^2.                                \tag{9}
$$
This is termwise weighted AM–GM on the omitted entries. The first multiplier is determined by finite sums when $\beta_t$ is constant beyond a finite index. Indeed the full sum of the first coefficient in (7), including only $i\ge2$, is
$$
  1-V-U^s-(s-1)VU^s-sCU^{s-1}\le1-V .
$$
The second coefficient divided by its row mass $1/(1-V)$ is a probability distribution on $j$, stochastically increasing in $t$ by its generating function. In particular a nonincreasing $\beta_t$ makes the **numerator** of the second multiplier, after replacing the first sum by $1-V$, nonincreasing in $t$. The bounded row and column tests justify (9) first on finite supports then generally.

The remaining numerical task is to majorize (1) at all admissible stationary moments. Formulas (3), (6), (8), (9) allow an ordinary finite matrix and explicit costs on omitted coordinates. They do not assert that the sign has already been certified.

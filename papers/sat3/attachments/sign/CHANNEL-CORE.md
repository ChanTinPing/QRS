# The common single-channel argument without a hierarchy

**3-SAT sign XV.** This is a self-contained proof of the common analytic input to the separate sign certificates. In particular, the stationary reduction used for **sufficiency** does not require a variational formula over hierarchies, a claim about global dynamics, or an assumption on atoms of the posterior. The two measures below come directly from scalar binomial thinning. The discrete sign certificates and the planting argument are separate.

## 1. A variational problem and its maximizers

Use $\lambda=3\alpha/2>0$. Let $X$ have a law on $[0,1)$ of positive mean and finite $E(1-X)^{-1}$; a channel consists of $P\in[0,1]$ with $E[P\mid X]=X$. Draw two independent lists, each containing $\operatorname{Pois}(\lambda)$ independent warnings $(z,Z)$, where
$$
 z=X_1X_2,\quad Z=P_1P_2
$$
for independent copies. Denote the two products of $1-z$ by $a,b$, and of $1-Z$ by $A,B$ respectively. Write
$$
 \begin{split}
 w&=a+b-ab,\qquad (U,V,F)=((1-a)b,(1-b)a,ab)/w,\\
 W&=A+B-AB,\qquad (u,v,f)=((1-A)B,(1-B)A,AB)/W .
 \end{split}
$$
Assume **scalar stationarity**: $U$ has the law of $X$. Under tilt $W/w$ the pair $(U,u)$ is a channel; call this update $\mathscr T$. Indeed condition on all the priors and use multilinearity of $W$ and $Wu$. Dead stars have weight zero.

For $\ell(x)=x\log x$, extended by zero at zero, and triples of independent copies define
$$
 \Phi=E\ell(W/w)-\frac{4\lambda}3 E\ell\!\left(
        \frac{1-P_1P_2P_3}{1-X_1X_2X_3}\right).
$$
No revelation ($P=X$) has score zero. Write $F_0$ for the score of full revelation ($P$ binary), equal to the negative expected log of vertex compatibility minus $4\lambda/3$ times the negative expected log of clause compatibility, both at the prior. **The sign application takes $F_0=0$.** These two channels are stationary.

The space of channels is weakly compact by the continuous tests of the conditional expectation identity. The score is continuous: truncate list lengths and denominators away from zero, using continuous cutoffs. Given the priors, each entropy ratio has mean one and is bounded above by reciprocal prior compatibility. Its positive entropy part therefore has conditional mean bounded by the negative log of prior compatibility. This is integrable since $w\ge a$ and $1-X_1X_2X_3\ge1-X_1$. The negative part of $\ell$ is bounded. Thus there is a maximizing channel.

Use the real Hilbert space of arrays indexed by $s\ge2,t\ge0$ with mass $1/[s(s-1)]$, writing $\int_\ell$ for summation. Put
$$
 c=EX^{t+1},\qquad n=EX^{s+t},\qquad m=EP^s X^t,\qquad d=c-m,
 \qquad r=E[((1-A)-(1-A)^s)(1-a)^t].
$$
Quantities such as $c,m,d$ in an array expression use entrywise arithmetic. All belong to this space: for example $0\le r\le E(1-a)^{t+1}$ and $E(1/a)<\infty$ by Poisson multiplication. Write $q$ for the updated moments. We will prove
$$
 \begin{split}
 \Phi-F_0&=\|r\|^2-\frac{2\lambda}3\int_\ell(c+2m)d^2,\\
 D_{\gamma'-\gamma}\Phi(\gamma)
      &=4\lambda\int_\ell m(q-m)(m'-m).
 \end{split}                                                         \tag{1}
$$
Taking $\gamma'=\mathscr T\gamma$ in the second line shows that **every maximizer is stationary**. Indeed every $m\ge n>0$ by conditional Jensen and the positive mean, so $q=m$ at any maximizer. The missing moments $s=0,1$ are fixed by calibration and the scalar law; polynomials determine laws on the square.

For the first line use $S(x)=-(1-x)\log(1-x)=\sum_{s\ge2}(x-x^s)/[s(s-1)]$. Relative to full revelation, the vertex and clause entropy losses are
$$
 E[-W\log W/w]=2\langle b_*,r\rangle-\|r\|^2,\qquad
 E\frac{S(P_1P_2P_3)}{1-X_1X_2X_3}=\int_\ell(c^3-m^3),
$$
where $b_*=E(1-a)^{t+1}$. Expand each denominator geometrically; at the vertex use $W=1-(1-A)(1-B)$ and independence of the two lists. The cross term is
$$
 \langle b_*,r\rangle=E[(1-b)(-A\log A)/w]=\lambda\int_\ell c(c^2-m^2).
$$
Indeed expand $-A\log A$ by marking one factor $1-Z$, with term $S(Z)$ times the unmarked product. This holds even at zero. By Poisson marking and conditioning on priors, the unmarked product contributes the old prior survival $a_0$, independent of the new pair. The multiplier becomes $(1-b)a_0/w=X_3/(1-zX_3)$ with $X_3=(1-b)a_0/(a_0+b-a_0b)$ of the required scalar law. Another geometric expansion proves the identity. All expansions use nonnegative terms with finite totals. Combining gives the first line of (1).

For the derivative allow general calibrated warnings at the *same* prior $z$. Let $T$ send a vector $h$ extended by zero below $s=2$ to
$$
             (Th)_{s,t}=E h(\operatorname{Bin}(s,A),\operatorname{Bin}(t,a))
$$
using independent thinnings given the list. Its row sums are at most one. The adjoint row at $(i,j)$ samples a list tilted by $A/a$, then independently samples
$s=i+\operatorname{NB}(i-1,A)$ and $t=j+\operatorname{NB}(j+1,a)$ counting failures before the specified successes. This follows by multiplying the binomial probabilities by $i(i-1)/[s(s-1)]$. Thus the adjoint preserves constants and $T$ is a contraction. Applying these two generating functions to a fresh list in $r$ gives
$$
 T^* r=c-q.                                                         \tag{2}
$$
In detail, the integrand after averaging the counts and including $A/a$ is
$$
 \frac A w\left(\frac{a(1-b)}w\right)^j
 \left[(1-B)-(1-B)^i\left(\frac A W\right)^{i-1}\right],
$$
exactly the moment deficit of the opposite orientation with tilt $W/w$.

Along a segment of warning laws let $D$ be the derivative of the array $E[(Z-Z^s)z^t]$. Marking a warning gives
$$
                 \dot r=\lambda T D,\qquad
                 \frac d{dt_{\rm seg}}\|r\|^2=2\lambda\langle c-q,D\rangle .       \tag{3}
$$
Indeed for a hit $p$ the binomial expansion of $(1-A+Ap)-(1-A+Ap)^s$ is the sum of $(1-p)((1-A)-(1-A)^s)$ and the binomial average of $p-p^i$. The first term cancels by calibration; the second gives (3) on expanding the prior as well. Differentiation in norm follows from the Poisson expansion: conditional on list length $l$ and any choices of report laws, the norm of the mean list vector is at most $(E(1-z)^{-1})^{l/2}$ by Jensen. Any fixed derivative order costs at most a polynomial in $l$ times a constant. For a segment of **site** laws the pair law instead varies quadratically and $D=-2m\dot m$ at each point. Differentiate the first line of (1) to obtain the second.

## 2. A direct isometry

For survival $x\in[0,1]$ and prior survival $a>0$, set
$$
 \mathbf v(x,a)_{s,t}=((1-x)-(1-x)^s)(1-a)^t,\qquad
 \mathcal V \mathbf v(x,a)=a^{(k-1)/2+i\eta}(x^{(j+1)/2+i\xi}-x).
$$
Take $0<a\le1$, positive-real-part powers of zero equal to zero, $j,k\ge0$ integral, $\xi,\eta\in\mathbb R$, and the spectral product measure
$$
 d\omega=
 \frac{|\Gamma((j-1)/2+i\xi)|^2}{2\pi j!}d\xi
 \ \frac{|\Gamma((k+1)/2+i\eta)|^2}{2\pi k!}d\eta ,
$$
summed over the indices. The pole at $j=1$ is paired with a vanishing difference. Then $\mathcal V$ is an isometry and its images have zero *unconjugated* pairing, even integrating just the inner $(j,\xi)$ coordinates at fixed outer coordinates for the elementary vectors. In particular $\mathcal U=\sqrt2\Re\mathcal V$ is a real isometry.

Here is a verification independent of any deeper tree model. The outer conjugated integral at each $k$ gives $(ab)^k/(a+b)^{k+1}$ by the beta integral, summing to $1/(a+b-ab)$. For the inner integral at positive $x,y$, first ignore centering by $x,y$. Write $H=x+y-xy$. The three contributions $j=0,1,\ge2$ are
$$
 \begin{array}{l}
 (x+y)\log(x+y)-x\log x-y\log y,\\[2pt]
 -xy\log\cosh(\log(x/y)/2),\\[2pt]
 \sum_{j\ge2}\dfrac{(xy)^j}{j(j-1)(x+y)^{j-1}}
      =xy+H\log(H/(x+y)).
 \end{array}
$$
For $j=0$ use multiplicative Parseval on $(1-e^{-xt})/\sqrt t$ in $dt/t$ (integrate the transform by parts); integration by parts in the product integral gives the first expression. For $j\ge2$ and the outer integral one uses
$\int|\Gamma(b+i\xi)|^2 e^{i\xi u}d\xi/(2\pi)=\Gamma(2b)[2\cosh(u/2)]^{-2b}$ for $b>0$, by Fourier inversion of Euler's beta integral. For $j=1$ subtract $xy$ from the real integrand before the gamma weight; this subtraction cancels on centering. Take $b\downarrow0$ in the difference of the Fourier formula at $u=\log(x/y)$ and zero: the limit is $-\log\cosh(u/2)$. Domination follows from the gamma recurrence, the second-order zero of the cosine difference and uniform exponential decay at infinity.

Write $D(x,y)$ for the sum of the three expressions. Centering gives
$$
 D(x,y)-xD(1,y)-yD(x,1)+xyD(1,1)
      =H\log H-(1-y)x\log x-(1-x)y\log y .
$$
This is precisely the inner lattice Gram by $S$ above. For the unconjugated pairing replace the uncentered kernel by $D(xy,1)$; it centers to zero since $D(z,1)-zD(1,1)=-z\log z/2$. All centered pairings converge absolutely by the diagonal and Cauchy–Schwarz. Zero survivals give zero vectors. The elementary span is dense by uniqueness of power series first in $1-x$ at each fixed $a$, then in $1-a$. The isometry and pairing assertions extend by continuity; zero inner pairing for general inputs holds at almost every outer coordinate by $L^1$ convergence of the products.

## 3. The real response operator

Define
$$
 \begin{split}
 M &= E[(1-z)^{(k-1)/2+i\eta}(1-Z)^{(j+1)/2+i\xi}],\qquad
 M_F=E(1-z)^{(k+1)/2+i\eta},\\
 S_\gamma&=e^{\lambda(M-1)},\quad S_F=e^{\lambda(M_F-1)},\qquad
 w_\gamma=|S_\gamma|^2,\quad w_F=|S_F|^2,\quad
 K_\gamma=\mathcal U^*w_\gamma\mathcal U.
 \end{split}
$$
Here $F$ as a subscript means full revelation; $S_F$ depends only on outer coordinates. These definitions use the current **warning** law, possibly on a segment not induced by a single site law. Jensen gives $|M|\le1$ since $E[\sqrt{1-Z}\mid z]\le\sqrt{1-z}$ and all exponents are no worse than this pair of real parts. Thus $0\preceq K_\gamma\preceq I$.

The complex images satisfy
$$
 \mathcal V E \mathbf v(1-Z,1-z)=M-M_F,\qquad
 \mathcal V r=S_\gamma-S_F,\qquad \mathcal V(Th)=S_\gamma\mathcal V h .
$$
The first two identities are calibration and Poisson multiplication. The last one follows from the binomial identity in (3): on $\mathbf v(x,a_0)$ the thinning at $A,a$ gives $\mathbf v(Ax,aa_0)-x\mathbf v(A,aa_0)$, whose image is $a^{(k-1)/2+i\eta}A^{(j+1)/2+i\xi}\mathcal V \mathbf v(x,a_0)$. Average and extend by continuity. All expectations here exist in norm by the reciprocal prior survival bounds and contraction.

The key identity for arbitrary real $h$ is
$$
 \boxed{\displaystyle \langle c-q,h\rangle
       =\frac1{\sqrt2}\int (w_\gamma-w_F)\mathcal U h\,d\omega .}        \tag{4}
$$
In fact by (2) the left side is the real part of the integral of
$(\overline{S_\gamma}-\overline{S_F})S_\gamma\mathcal V h$.
The difference from $(w_\gamma-w_F)\mathcal V h$ is
$-\overline{S_F}(\mathcal V r)(\mathcal V h)$, which integrates to zero by inner unconjugated orthogonality. **It is the reference term only that disappears.** This argument does not integrate $\mathcal V h$ against a constant separately.

For the warning segment of (3), $w_\theta=w_0 e^{\theta x}$ with
$x=\sqrt2\lambda\mathcal U D$, $|x|\le4\lambda$. Thus
$$
 \frac d{d\theta}(c-q_\theta)=\lambda K_\theta D,\qquad
 g''(\theta)=2\lambda^2\langle D,K_\theta D\rangle
             =\int w_0 x^2 e^{\theta x}d\omega,\qquad g=\|r_\theta\|^2.   \tag{5}
$$
Here differentiating in $L^2$ is legitimate since $x$ is bounded and square-integrable. Equivalently, adding, at rate $\epsilon$ on each arm, a new type of warning calibrated to any *specified* prior, and differencing two such additions at zero rate, gives $K_\gamma D$ instead of $\lambda K_\gamma D$ per added unit of rate. Indeed the old Poisson multipliers are multiplied by the new Poisson multipliers. In (2) replace $c$ for the augmented lists by the new prior moment $E U^{t+1}$; this is identical in both additions. In (4) the additional full factors likewise agree. Each new mark with fixed prior below one has finite inverse survival at the prior, so all differentiations above apply.

## 4. The two coordinate formulas for precisely this operator

Here are details to identify the kernels used in [XI](NULL-RADIAL.md), [XIV](TWO-POLE-BARRIER.md) and the middle-band certificates. For $0\le x,y<1$ write
$$
 G(x,y)_{s,t}=s(s-1)x^{s-2}y^t,\qquad R_h(x,y)=\langle h,G(x,y)\rangle.
$$
Set
$$
 g_+(p)=\frac{u+pf}{1-pv},\qquad g_-(p)=\frac{v(1-p)}{1-pv},
$$
and $g_\pm^0$ the analogous maps at the prior. Under the old tilted star, let $D_+=(1-u)(1-v)$ and $D_-=v(1-v)$. Then
$$
 K_\gamma G(x,y)=
 E_{\rm tilt}\sum_\pm
 \frac{D_\pm^2}{(1-xv)^3(1-yV)}
      G(g_\pm(x),g_\pm^0(y)).                                        \tag{6}
$$
Terms with zero numerator are defined as zero. To see this take a new warning of prior $y\in(0,1)$; in a small mass of its reports compare $p=x$ to $p=x\pm\delta$ equiprobably. Use a common residual law to restore mean $y$ (choose the mass small enough), divide by that mass, then multiply by $2/\delta^2$. For $0<x<1$ the scaled input deficit difference tends to $G(x,y)$ in norm. In the Poisson insertion rule after (5), the two orientations give output moments, at each $(s,t)$, with integrands
$$
       \frac{1-pv}{1-yV}\,g_\pm(p)^s g_\pm^0(y)^t .
$$
For the reverse orientation interchange the old arms. The scaled **deficit** difference is the second derivative of these moment integrands. For a fractional linear map $g=(k+lp)/(1-vp)$, the second derivative of $(1-pv)g^s$ equals $s(s-1)g^{s-2}(l+vk)^2/(1-pv)^3$, proving (6). Compact interior denominators allow coordinatewise differentiation, and continuity gives the cases $x=0$ or $y=0$.

The expectation in (6) is a norm integral. Indeed $\|G(x,y)\|=\sqrt2(1-x^2)^{-3/2}(1-y^2)^{-1/2}$. For the forward branch, $1-g_+(x)=(1-u)(1-x)/(1-xv)$; for the reverse, $1-g_-(x)=(1-v)/(1-xv)$. Thus at fixed $x<1$ the possible singular factors from the first coordinate are canceled by $D_\pm^2$. The second coordinate costs at most a constant times $(1-U)^{-1/2}+(1-V)^{-1/2}$, integrable since the tilt preserves the old prior law. This also justifies pairing against any lattice vector.

At no revelation $u=U,v=V$ and (6) is XI (6). At a general channel take inner products of (6) with $C h$, where $C$ multiplies by $c_{t+1}=EY^{t+1}$ for an independent $Y\sim\pi$. Use self-adjointness and $R_{C h}(x,y)=E YR_h(x,Yy)$; **the same independent $Y$ multiplies both the weight and the argument**. This is XIV (3) for $2\lambda K_\gamma C$. This connection needs neither a density hypothesis on the prior nor an identification of the moving norm with the norm of conjugate thinning.

## 5. Two usable comparisons

**From no revelation.** On the segment from no revelation of each warning to the target reports, write $Y=m^2-n^2$, so $D=-Y$. Assume stationarity of the target site channel. The output moment arrays at the two ends are $n,m$. For any $a,b$ with
$$
 \int_0^1(1-u)e^{ux}du\ \le\ a+b\int_0^1 e^{ux}du\quad(x\in\mathbb R),
$$
(5) gives $g(1)-g(0)-g'(0)\le a g''(0)+b(g'(1)-g'(0))$. Combining (1) and (3), and using that the null channel has score zero, yields
$$
 \frac{\Phi}{\lambda}
 \le 2\lambda a\langle Y,K_NY\rangle
    -\int_\ell (m-n)^2\left[2n+\frac43(m-n)-2b(m+n)\right].          \tag{7}
$$
Here $K_N$ is $K$ at no revelation. In particular no unproved stationarity of an optimizer with the second moment constrained to a bin is used. One first takes an unconstrained maximizer, then locates its bin.

**From full revelation.** Put $R=c^2-m^2$ so $D=R$ and $x=\sqrt2\lambda\mathcal U R$ in (5). Then $g(0)=g'(0)=0$, hence
$$
 \|r\|^2=\int w_F(e^x-1-x)\,d\omega,\quad
 \int w_F x(e^x-1)d\omega=2\lambda\langle d,R\rangle,\quad
 \langle d,h\rangle=\frac1{\sqrt2}\int w_F(e^x-1)\mathcal U h\,d\omega,
$$
where the latter two identities use stationarity. Suppose $2\lambda C^{1/2}K_F C^{1/2}\preceq q_* I$ and $2\lambda C^{1/2}K_\gamma C^{1/2}\preceq Q I$. At full revelation, $K_F=T_F^*T_F$ by inner unconjugated orthogonality since $S_F$ has no inner dependence. This thinning acts independently at each $s$ by $E[a J_a]$ on the $t$ variable where $J_a$ is binomial averaging, giving precisely the rows of [North IV](../estimates/FULL-ROWS.md).

Take $\theta,\eta>0$ with $\theta q_*+\eta Q\le q_*$. Cauchy–Schwarz with $h=cd$ gives
$$
 \int w_F\frac{(e^x-1)^2}{\theta+\eta e^x}\,d\omega
        \ge \frac{4\lambda}{q_*}\int_\ell c d^2 .
$$
Consequently any scalar inequality
$e^x-1-x\le a x^2+b x(e^x-1)-r_*(e^x-1)^2/(\theta+\eta e^x)$ with $a,r_*\ge0$ gives
$$
 \frac{\Phi-F_0}{\lambda}
   \le\int_\ell c d^2
      \left[a q_* y^2+2 b y-\frac{4r_*}{q_*}-2+\frac43(2-y)\right],
 \qquad y=2-d/c .                                                   \tag{8}
$$
This is the full-end input of XIII–XIV. The two comparisons use the *same* real operator derived from (4); the numerical estimates for its norms and omitted tails need separate verification.

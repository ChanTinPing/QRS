# 3-SAT North III. Two Stieltjes coordinates for the posterior recursion

Internal draft. Use the fixed-prior posterior recursion $\mathscr T$ of [Weak Split §3](../derivative/WEAK-SPLIT.md) and the path stability test of [Positive Spine §§1–2](../derivative/POSITIVE-SPINE.md). The call-coordinate path in the latter acts on signed measures over priors and posterior thresholds. Here the path acts on a continuous family of **scalar function values**, requires no conditioning at a numerical prior and has a strictly larger order cone. This gives an iteration rule, not a positive-score exclusion by itself.

## 1. The field

A channel $\gamma$ is a law of $(X,P)$ with fixed $X\sim\pi$ in $[0,1)$ and $E[P\mid X]=X$. Assume $\pi$ stationary, $E(1-X)^{-1}<\infty$. Write $N$ for $P=X$, $F$ for full revelation. Define on $0\le z,w<1$
$$
 R_\gamma(z,w)=E\frac{P^2}{(1-zP)(1-wX)}
 =\sum_{s\ge2,t\ge0}m_{s,t}z^{s-2}w^t,\qquad m_{s,t}=E[P^sX^t].         \tag{1}
$$
The field determines $\gamma$ by power series and moment uniqueness on the square. For the two gaps we have
$$
 \begin{aligned}
 R_\gamma-R_N&=E\frac{(P-X)^2}{(1-zP)(1-zX)^2(1-wX)},\\
 R_F-R_\gamma&=E\frac{P(1-P)}{(1-z)(1-zP)(1-wX)} .
 \end{aligned}                                                        \tag{2}
$$
These follow by subtracting the tangent at $X$ or using the chord through zero and one. Conditional convex order implies pointwise order of $R$ by the positive second derivative in $P$.

The converse fails as soon as $\pi$ has a positive mass in the open interval. For each such $x$, let $a=\min(x,1-x)/4$. Use the report $x\pm a$ equally likely in channel 1 and in channel 2 mix probability $.6$ of $x$ with $.4$ of $x\pm2a$ equally likely. Outside this set use the prior. For $\varphi_z(p)=p^2/(1-zp)$ the excess above $\varphi_z(x)$ of a symmetric displacement of size $d$ is
$d^2/[(1-zx)((1-zx)^2-z^2 d^2)]$. Hence channel 2 has the larger $R$, but has smaller expected $|P-X|$ and larger conditional variance. This also illustrates why a transmission bound in the new order need not follow from the call order alone.

## 2. The positive transfer on the field

Take an old independent two-sign Poisson star at channel $\gamma$, with $\lambda$ per sign. Write $U,V,C$ for its two oriented hit probabilities and free probability after conditioning compatibility at the prior. Use $u,v,c$ for the corresponding posterior probabilities under the old tilted law: if the posterior no-hit products are $A,D$ then
$$
 W=A+D-AD,\qquad (u,v,c)=((1-A)D,(1-D)A,AD)/W .
$$
Tilt the posterior draws by $W/W_{\rm prior}$ at each bare environment; dead reports have no mass. Independently take $(b,B)\sim\gamma$. Set
$$
 \begin{array}{ll}
 z_+=B(v+zc)/(1-zu), & z_-=Bv(1-z)/(1-zv),\\
 w_+=b(V+wC)/(1-wU), & w_-=bV(1-w)/(1-wV).
 \end{array}                                                         \tag{3}
$$
The new positive operator is
$$
 \boxed{\displaystyle
 (\mathcal D_\gamma f)(z,w)
 =2\lambda E\,B^2\left[
 \frac{(1-u)^2(1-v)^2 f(z_+,w_+)}{(1-zu)^3(1-wU)}
 +\frac{v^2(1-v)^2 f(z_-,w_-)}{(1-zv)^3(1-wV)}\right].}               \tag{4}
$$
Both maps in (3) remain in the domain whenever the associated numerator weight is nonzero: $z_+\le B$, with strict inequality for $B=1,z<1$ unless $v=1$; the minus case is immediate. At zero weight set the entire term to zero without evaluating the field. The prior map has $w_\pm\le b<1$.

For a segment $\gamma_a=(1-a)\gamma_0+a\gamma_1$,
$$
       \frac d{da}R_{\mathscr T\gamma_a}
              =\mathcal D_{\gamma_a}(R_{\gamma_1}-R_{\gamma_0}).     \tag{5}
$$
Consequently $\mathscr T$ is order-preserving for the pointwise order in (1) and
$$
 R_{\mathscr T\gamma_1}-R_{\mathscr T\gamma_0}
     =\left(\int_0^1\mathcal D_{\gamma_a}\,da\right)(R_{\gamma_1}-R_{\gamma_0}).
                                                                         \tag{6}
$$

**Proof.** Differentiate at one marked variable in a pair, with $2\lambda$ for its two possible positions in each sign. Use $(x,p)$ for that site, with signed law $\gamma_1-\gamma_0$. The added tilt is $(1-p Bv)/(1-x bV)$. For positive insertion the posterior map is $(u+pBc)/(1-pBv)$, for the reverse orientation it is $v(1-p B)/(1-p Bv)$, with the analogous substitutions for the prior. Thus the prior denominator in the two cases is respectively
$$
        (1-wU)(1-xw_+),\qquad (1-wV)(1-xw_-).
$$
The posterior factor has the form
$$
     (1-\beta p)\varphi_z\!\left(\frac{k+l p}{1-\beta p}\right)
     =\frac{(k+l p)^2}{1-zk-(\beta+zl)p}.
$$
Up to an affine function of $p$ this is
$$
     \frac{(l+k\beta)^2}{(1-zk)^3}
             \frac{p^2}{1-p(\beta+zl)/(1-zk)} .
$$
Use $\beta=Bv$ and $(k,l)=(u,Bc)$ or $(v,-Bv)$. The affine terms cancel at fixed $x$, giving exactly (4). When $v=B=1$ the posterior outputs on live states are constant; the contribution after multiplying by the likelihood is affine also at the killed input. This justifies the zero convention.

All tests at a fixed interior $(z,w)$ are bounded. Differentiation can be done conditional on finite list lengths and priors by mixing the channel choice independently at each site. For every pattern the tilt integrates to one; polynomial arity moments justify summing and integrating. The two terms on the right of (5) have integrable absolute values: the respective nonnegative quadratic remainder under each marked law is the original perspective minus its tangent at zero. The value and derivative there are bounded at fixed $z$, and the remaining prior denominator can cost at most $(1-w)^{-1}(1-b)^{-1}$. This bound also applies to the integrated operator in (6).

## 3. Escape criterion and application to the log direction

Suppose $\gamma$ is stationary. Put $f=R_\gamma-R_N$ or $R_F-R_\gamma$. At a local maximum of the split score, for each $z,w<1$ the quantities
$$
                         (\mathcal D_\gamma^j f)(z,w),\qquad j\ge0    \tag{7}
$$
are bounded in $j$. This includes the purely soft case. Indeed start with an admissible line from $\gamma$ toward the corresponding endpoint, reversing the derivative sign for $N$. Differentiation of the finite tree gives (7) as the field of its $j$-step moment velocity. To justify composition, condition on all arities and scalar priors in the exposed tree and mark the varying leaf. The other branches have the stationary law. The affine cancellation holds successively up the path, since the scalar marginal and conditional means do not change. The signs of the two initial report-law comparisons in convex order give nonnegative integrands after this cancellation; equivalently apply the path identity in Positive Spine to the nonnegative call difference and a test with positive second derivative. The finite-tree variation is bounded at each fixed depth by twice the expected boundary size times the test bound.

For a direct uniform bound let $h^j_{s,t}$ be the corresponding signed moment velocity, with the same sign convention as (7). All these entries are nonnegative by conditional convex order. Positive Spine (2) gives
$\sum m_{s,t}(h^j_{s,t})^2/[s(s-1)]\le C_0$ uniformly in $j$. At the selected scalar law $\pi$ the upper support endpoint is one: a positive mass above some $a>0$ and arbitrarily many pairs above $a$ on just one sign force the field arbitrarily close to one. Thus for each $\max(z,w)<r<1$ we have $m_{s,t}\ge c_{s+t}\ge r^{s+t}\Pr(X\ge r)$ by conditional Jensen. Cauchy–Schwarz in (1) now yields a uniform bound in (7).

In particular if a nonzero field $g$ satisfies $0\le g\le R_F-R_N$ and $\mathcal D_\gamma^k g\ge(1+\epsilon)g$ pointwise for some $k\ge1,\epsilon>0$, this stationary candidate cannot be a local maximum: the powers on $R_F-R_N$ are the sum of the two bounded sequences. A subsolution can be supported on a smaller set by setting it to zero elsewhere. One need not implement $g$ as a legal signed law or put a hard atom in $\gamma$.

For [Abstraction X's log loss](../sign/SOFT-LOG.md),
$$
         \mathcal L(\gamma)=\int_0^1 z(R_\gamma-R_N)(z,0)\,dz.         \tag{8}
$$
At a soft stationary point the derivative after $j$ updates along the direction $\gamma-N$ is the integral with $\mathcal D_\gamma^j(R_\gamma-R_N)$ instead. This follows by the same leaf marking and nonnegative integration. Absolute integrability at fixed depth follows by truncation or by bounding the posterior log on each marked pattern by the sum of incoming logs under the independent opposite-list inverse factor, as in Abstraction X §1; for a finite tree the argument can be applied recursively with uniform moment bounds for the bounded-depth channel mixtures. Equation (8) alone does not give a uniform-in-$j$ bound at the unbounded endpoint $z=1$, nor does strict one-step growth of that weighted integral by itself imply a subsolution in (7).

This provides a common, continuous-coordinate test space for all the posterior channels. The outstanding step is a uniform expanding witness or a direct negative score bound in the remaining soft region.

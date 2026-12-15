# A comparison from one row test

A field estimate is a pointwise inequality. The required conclusion is a quadratic inequality. This note gives a direct passage between the two, using only convex combinations of finitely many trial points at a time. It applies to the moving kernel in [the two-pole argument](TWO-POLE-BARRIER.md). We give the normalization explicitly since the placement of the prior average matters.

## 1. Statement

Consider two bounded symmetric kernels $K,L$ on a set of points. Extend each bilinearly to the convex hull of those points and zero. We use $x,y,z$ for elements of this hull. Assume $K$ is a Gram kernel. We only need
$$
 K(y,y)-2r K(x,y)+r^2 K(x,x)\ge0 .
$$
Assume also that for $r>1$ and every real $b$,
$$
 K(y,z)-r K(x,z)\ge b\quad\text{for all }z
 \quad\Longrightarrow\quad L(y,x)-r L(x,x)\ge b .                    \tag{1}
$$
In particular this holds if the column $L(\cdot,x)$ is an average of columns of $K$ of total mass at most one. The zero trial implies $b\le0$. A quadrature depending on $x$ is allowed. No positivity of the quadratic form of $L$ is required.

Then $L(x,x)\le K(x,x)$ throughout the hull. The [Lean theorem](../../../../lean/lean-4.34.1/Response/SAT/Test.lean) only needs a common bound for $|K(x,y)|,|L(x,x)|$ and closure under mixing as seen by the kernels. The underlying trial space need have no topology.

## 2. Proof

Fix $r>1$ and write $D=L-rK$. Suppose $D(x,x)\ge a>0$. Put $c=(r-1)a/2$. We claim that some $y$ satisfies
$$
                    D(x,y)\ge D(x,x)+c .                             \tag{2}
$$
Otherwise consider the shifted Gram kernel
$$
 A(y,z)=K(y,z)-rK(x,y)-rK(x,z)+r^2K(x,x).
$$
For each $y$ there must be a $z$ with $A(y,z)\le-c$. Indeed, if $A(y,z)\ge-c$ for every $z$, (1) with $b=-c+rK(x,y)-r^2K(x,x)$ gives $D(x,y)\ge rD(x,x)-c$, proving (2).

This is impossible. The diagonal of $A$ lies in $[0,M]$ for a fixed finite $M$. Replacing $y$ by $(1-t)y+tz$ changes its diagonal value by at most $-2t(1-t)c+t^2 M$. A single sufficiently small $t>0$ would give a uniform decrease forever.

Now replace $x$ by $(1-t)x+ty$ with $y$ given by (2). The increase in $D(x,x)$ is at least $2t(1-t)c-2t^2\sup_z|D(z,z)|$. This too is uniform for a sufficiently small fixed $t>0$, contradicting boundedness. The two contradictions use the [same elementary lemma](../../../../lean/lean-4.34.1/Response/SAT/Barrier.lean). Thus $L(x,x)\le rK(x,x)$ for each $r>1$. Let $r$ decrease to one.

## 3. Application to the moving posterior

Use the notation of [the channel argument, (6)](CHANNEL-CORE.md). Denote its real response by $K_\gamma$, the rate by $\lambda$ and multiplication by $c_{t+1}=E Y^{t+1}$ by $C$. Here $Y$ is an independent prior. The generating field of $C f$ at $(p,b)$ is the average of $Y R_f(p,Yb)$. Write $G_i=G(p,b)$ at $i=(p,b)$ with $0\le p,b<1$. Use the lattice weights $1/[s(s-1)]$ throughout.

Take $Q=1.954$, let $g,h$ be the rational function and polynomial of [the two-pole barrier, §2](TWO-POLE-BARRIER.md), and put
$$
 W(p,b)=(1-p)^{-3/2}g(b),\qquad \Psi(p,b)=(1-p)^{-3/2}h(b).
$$
Let $A$ be the positive substitution rule for $2\lambda K_\gamma$ on fields, before applying the independent prior average. The estimates in §§2–4 of that paper give $A W\le Q\Psi$. The input $E[Y h(Yb)]\le g(b)$ gives $C\Psi\le W$. Consequently $C A W\le Q W$. This order lets us use the bounded Gram kernel
$$
 K(i,j)=\frac{\langle G_i,C G_j\rangle}{W(i) W(j)},\qquad
 L(i,j)=\frac{2\lambda\langle C G_i,K_\gamma C G_j\rangle}{Q W(i) W(j)} .
$$
Indeed the unnormalized first numerator is
$$
 \frac{2}{(1-pp')^3}\, E\frac{Y}{1-Ybb'} .
$$
Use $(1-pp')^2\ge(1-p)(1-p')$, $g\ge1$ and the inverse moment to bound $K$. Symmetry of $L$ follows from the symmetric two-mark response. For each fixed $i$, apply $C A$ to the function $j\mapsto W(j) K(i,j)$ and divide by $Q W(j)$. The result is $L(i,j)$, since the input field is $R_{C G_i}/W(i)$. Positivity and $C A W\le QW$ give both boundedness of $L$ and (1). In particular there is no need to take a second iterate of the response.

The conclusion after rescaling is
$$
 2\lambda\langle C f,K_\gamma C f\rangle\le Q\langle f,C f\rangle
$$
for every finite positive mixture $f$ of the generators. This is the direction needed at the moving endpoint: $f_{s,t}=E[(P-P^s)X^t]$. The Green function $\min(P,p)(1-\max(P,p))$ integrated against $G(p,X)$ gives this vector after averaging. To pass to the integral one can restrict to interior compact rectangles, then use increasing limits for the nonnegative kernels on both sides. The application still requires the actual row estimates and the identification of the marked costs. The abstract comparison proves neither of these inputs.


## 4. Sampling the integral direction

The singular end of the generating field can be handled without a singular sampling weight. Draw $u$ uniformly on $(0,1)$, independently of $(P,X)$, and take $p=1-u^2$. The weight needed on the **normalized** generator is
$$
 2u\,\min(P,p)(1-\max(P,p))W(p,X)\le 2g(X)\le3.8.
$$
This uses $1-\max(P,p)\le u^2$. Divide by four and assign the leftover mass to the zero trial. This represents one quarter of $f$. In particular the bounded-kernel result for independent samples applies directly, with no second moment of the prior inverse required for this step.

The formal comparison extends [from points to finite mixtures](../../../../lean/lean-4.34.1/Response/SAT/Trial.lean), using a [nonnegative series for the reference kernel](../../../../lean/lean-4.34.1/Response/SAT/Row.lean). [Bounded reweighting and passage to a probability law](../../../../lean/lean-4.34.1/Response/SAT/Transfer.lean) use the empirical replication lemma from [the scalar calculation](../../../../lean/lean-4.34.1/Response/SATModel/Convolution.lean). The two samples in that lemma are independent. Identifying the resulting double integral with the actual response is a further step.


## 5. Reading a pair of marks directly from entropy

Use survival coordinates for the two inserted warnings. Fix the old posterior arms $a,b\in[0,1]$ and let $x,y$ be the two posterior mark survivals. The two possible posterior compatibilities are
$$
 H_+(x,y)=ax+by-abxy,\qquad H_-(x,y)=b+a(1-b)xy .
$$
The first places the marks on opposite sides, the second on the same side. For the other choices of side interchange the old arms. In either case write $w$ for the corresponding prior compatibility, fixed in this calculation.

For a function $F$ of a survival define its binary interpolation error at $p$ by
$$
 D_p F=(1-p)F(0)+pF(1)-F(p),\qquad
 G_p(x)=\min((1-p)x,p(1-x)).
$$
The [one-variable formula](../../../../lean/lean-4.34.1/Response/SAT/Green.lean) $D_pF=\int_0^1 G_p F''$ follows by integrating the derivative of $(x-r)F'(x)-F(x)$ on the two subintervals with $r=0,1$. Substituting $x=u^2$ gives the sampling rule of §4 in survival coordinates.

Write $H=A+Bx+Cy+Dxy$ and $\Delta=AD-BC$. For either orientation above and $\ell(v)=v\log v$,
$$
 D_p^x D_q^y \ell(H/w)=
 \frac1w\int_{(0,1]^2}
 G_p(x)G_q(y)\frac{2\Delta^2}{H(x,y)^3}\,dx\,dy .                     \tag{2}
$$
This is a fixed-background identity. To see the coefficient first suppose $H>0$ on the closed square. The term $H\ell(1/w)$ is affine in each coordinate and disappears. Two derivatives of $\ell(H)$ in $x$ give $(B+Dy)^2/H$. Differentiating twice in $y$ gives exactly $2\Delta^2/H^3$. Apply the [two Green integrals](../../../../lean/lean-4.34.1/Response/SAT/Bend.lean). In particular the positive and negative orientations give $\Delta=-ab$ and $\Delta=ab(1-b)$ respectively.

The boundary case does not require differentiability of entropy at zero. For $H_+$ set $k=1$ and for $H_-$ set $k=b$. Then $kD=\Delta$. Replace $H$ by $H+k\epsilon$ and divide the whole identity by $(1+\epsilon)^2$. This cancels the determinant change **exactly**. For $k>0$ and $H$ positive on $(0,1]^2$, the integrand now increases to the desired one as $\epsilon\downarrow0$, while the finite combination on the left converges by continuity. The [limit proof](../../../../lean/lean-4.34.1/Response/SAT/MixedGreen.lean) gives integrability as well as equality. If $b=0$ in the second orientation, $H=axy$ and the double difference vanishes by the product formula for $\ell$. If both arms vanish in the first orientation the function is zero. [Both formulas](../../../../lean/lean-4.34.1/Response/SAT/MarkPrice.lean) include these cases. As in Lean use $0$ for the term with vanishing numerator and denominator.

The identity explains the two powers of the determinant and the different exponents on the posterior and prior factors. The double interpolation error applies directly to a comparison against binary revelation. The comparison against a deterministic prior uses a different, tangent remainder. Averaging over the calibrated marks and the old star is a separate step.


## 6. From a calibrated pair law to the integral in (2)

Let $M$ be the binary report law for a warning, and $N$ another calibrated report law on the same prior survival. If a pair drawn from $N$ is $(v,p)$, replace its posterior survival by a Bernoulli variable of mean $p$, keeping $v$. The result has law $M$. Indeed for every continuous test its expectation after resampling depends only on the integrals of functions of $v$ and of $p$ times functions of $v$. Calibration identifies both. The [measure identity](../../../../lean/lean-4.34.1/Response/SAT/Paint.lean) transfers integrability as well as equality of expectations.

Draw the two warnings independently of each other and the old arms. Redrawing both, subtracting each single redraw and adding the unaltered sample gives the [double interpolation error](../../../../lean/lean-4.34.1/Response/SAT/PaintProd.lean). The four corresponding integrals exist by the original arm bounds. In the compensated entropy used for differentiating, the extra term is affine in each mark and disappears. The two placements have precisely the [product laws](../../../../lean/lean-4.34.1/Response/SAT/Place.lean) in the Poisson derivatives. Thus the [actual second mark](../../../../lean/lean-4.34.1/Response/SAT/Joint.lean) equals $2\lambda^2$ times the sum over the two orientations of the expectation of (2) under $N,N$ and the independent old arms. In the opposite placement one may interchange the old arms, which are identically distributed.

[The formulas for both directions](../../../../lean/lean-4.34.1/Response/SAT/MarkCost.lean) apply this calculation to $N$ obtained from two target reports or from one target and one fully revealing sibling. The background may be the original revealing channel or the target. No stationarity of the target is needed in this identification.

For the revealing background the resulting estimate uses [four geometric sequences](../estimates/GEOMETRIC-ROWS.md). This separate row test exploits the fact that both posterior arms are binary.

## 7. A probability kernel for the row comparison

[Transport](../../../../lean/lean-4.34.1/Response/SAT/GTransport.lean) gives a sufficient condition for the row implication. Each column of the normalized moving kernel may sample a reference column with a nonnegative integrable weight of mean at most one. A lower bound $C\le 0$ is preserved after this sampling, even if some mass is lost. The same calculation gives the entrywise bound for the moving kernel.

The [reference calculation](../../../../lean/lean-4.34.1/Response/SAT/GAxis.lean) uses survival $u=1-p$ and prior failure $v=b$. For two such points its unnormalized kernel is
$$
 \frac{2}{(u+u'-uu')^3}\, E\frac{Y}{1-vv'Y}.
$$
[The power series](../../../../lean/lean-4.34.1/Response/SAT/GCore.lean) has nonnegative coefficients $(n+2)(n+1)c_{t+1}$. Dividing at each point by any weight at least $u^{-3/2}$ bounds it by $2E(1-Y)^{-1}$. [The resulting comparison](../../../../lean/lean-4.34.1/Response/SAT/GFrame.lean) works on all finite mixtures given symmetry and the weighted column representation. The construction and the mass bound for this representation are separate obligations.


## 8. The actual change of column

Fix the two old arms, an orientation, the second point $j=(u',v')$ and the independent prior $Z$ used at that point. Let $H$ be the posterior compatibility of §5 and $H_0$ its prior counterpart. The [Lean coefficients](../../../../lean/lean-4.34.1/Response/SAT/PlaneModel.lean) label the arms in reverse order for opposite placements. Put
$$
 R=H(1,u'),\quad R_0=H_0(1,1-v'Z),\qquad
 j_*=\left(\frac{H(0,u')}{R},\,1-\frac{H_0(0,1-v'Z)}{R_0}\right).
$$
For positive prior arms and nonzero posterior determinant, [the new point](../../../../lean/lean-4.34.1/Response/SAT/GDest.lean) belongs to the domain. The posterior factor and the prior factor separate since both compatibilities are affine in the first mark. In particular with $i=(u,v)$ and $Y$ independent,
$$
 E_Y\frac{2\Delta^2 YZ}
 {H(u,u')^3 H_0(1-vY,1-v'Z) W(i)W(j)}
 =
 \frac{Z\Delta^2 W(j_*)}{R^3R_0 W(j)}K(i,j_*).
$$
This [identity](../../../../lean/lean-4.34.1/Response/SAT/GFactorK.lean) uses precisely one prior average on the right. [Zero determinants](../../../../lean/lean-4.34.1/Response/SAT/GJump.lean) contribute zero, so no change of column is required when the destination would be undefined.

Multiply by $2\lambda/Q$, average over the old arms and $Z$, and **sum** the two orientations. The result is the normalized moving kernel $L$. Its [column representation](../../../../lean/lean-4.34.1/Response/SAT/GMeasure.lean) requires an integrable multiplier with total at most one. For [symmetry](../../../../lean/lean-4.34.1/Response/SAT/GPivot.lean), exchange $Y,Z$ and the two marks, also exchanging the iid old arms for opposite placements. At fixed live prior arms both prior denominators are bounded away from zero as $Y,Z$ range over the unit square. This justifies the inner interchange. [The finite comparison](../../../../lean/lean-4.34.1/Response/SAT/GMoving.lean) follows with the multiplier budget still an explicit hypothesis.


## 9. Removing the need for a bounded sampling weight

There is a shorter alternative to §4. Suppose $U,V$ are integrable on the product of two independent copies of a probability space and their difference is measurable. Suppose further that
$$
 U(x,y)-V(x,y)=a(x)a(y)(K(i(x),i(y))-L(i(x),i(y)))
$$
for a nonnegative function $a$. Then $EV\le EU$ under the hypotheses of §8. The function $a$ need not be bounded.

First, the finite comparison extends to [arbitrary nonnegative coefficients](../../../../lean/lean-4.34.1/Response/SAT/GScaleMix.lean) by scaling and placing surplus mass at the zero trial. Next let $D=U-V$ and discard every sample $x$ with $D(x,x)>n$. In the quadratic sum this sets some weights to zero. The diagonal is now bounded above by $n$, so [empirical replication](../../../../lean/lean-4.34.1/Response/SAT/Sample.lean) proves that the integral of the truncated difference is nonnegative. Dominated convergence with $|D|$ gives the [integral comparison](../../../../lean/lean-4.34.1/Response/SAT/GSampled.lean). This works even when the expected diagonal cost is infinite. In particular we can leave the Green integrals in their original coordinates once joint integrability has been proved.


## 10. Identification of the reference cost

Draw $(X,P)\sim\nu$ and independently a uniform $u\in(0,1]$. At this node take $i=(u,X)$ and the coefficient $a=G_{1-P}(u)W(i)$. For an independent copy denoted by primes, set $U=aa'K(i,i')$. The weights cancel. With $n=s-2$ the [one-dimensional integral](../../../../lean/lean-4.34.1/Response/SAT/GArc.lean) is
$$
 \int_0^1 G_{1-P}(u)(1-u)^n\,du
 =\frac{P-P^{n+2}}{(n+2)(n+1)}.
$$
Apply the power series in §7. The contribution at $(s,t)$ to $EU$ is [exactly](../../../../lean/lean-4.34.1/Response/SAT/GPacket.lean)
$$
 \frac{c_{t+1}}{s(s-1)}\left(E[(P-P^s)X^t]\right)^2.
$$
The sum is the already convergent clause Gram series for the revealing channel against $\nu$. Since the terms are nonnegative, the [integrated series](../../../../lean/lean-4.34.1/Response/SAT/GIsum.lean) proves integrability on the product law and [identifies its integral](../../../../lean/lean-4.34.1/Response/SAT/GRTotal.lean) with the full-to-target gap. In particular no second moment of the inverse prior or diagonal moment of $K$ has been used.


## 11. Identification of the moving cost

The target law in the last cost is $\nu$ itself. Fix either orientation and sample the two nodes of §10, the two old arms and two independent fully revealing siblings. [Regrouping these samples](../../../../lean/lean-4.34.1/Response/SAT/GWeave.lean) gives exactly the distribution of §6 with the two inserted warnings made from a target report and a fully revealing sibling. The Green integrand is [nonnegative and integrable](../../../../lean/lean-4.34.1/Response/SAT/GCollect.lean), since its conditional integral at fixed arms and marks equals the integrable entropy difference. Thus this [rearrangement](../../../../lean/lean-4.34.1/Response/SAT/GPhysical.lean) preserves the expected charge.

Condition on sibling priors $Y,Z$. The sibling posteriors are [two independent Bernoulli draws](../../../../lean/lean-4.34.1/Response/SAT/GTwice.lean). If either is zero the corresponding warning has posterior survival one, and $G_1$ vanishes. When both equal one the posterior survival at the first node is $1-P$ and the prior survival is $1-XY$. This explains the [single factor $YZ$](../../../../lean/lean-4.34.1/Response/SAT/GInvoice.lean) in §8. It accounts for the two Bernoulli draws, not for redrawing the old star.

Write $B$ for the [sum over the two placements](../../../../lean/lean-4.34.1/Response/SAT/GDebit.lean) of the expectation of the resulting integrand. Then the actual moving cost is $2\lambda^2 B$. By [cancelling the two field weights](../../../../lean/lean-4.34.1/Response/SAT/GUnscale.lean), the integral of $V$ in §9 equals $(2\lambda/Q)B$. We conclude that
$$
       \mathrm{costSingle}(\lambda,\mathrm{full},\nu,\nu)
       \le \lambda Q\,\mathrm{gap}(\mathrm{full},\nu).
$$
[The Lean implication](../../../../lean/lean-4.34.1/Response/SAT/GRealPrice.lean) uses a regular prior, calibration, nonnegative rate and a gauge with the column budget of §8. It does not need stationarity of the target. For $Q=1.954$ this leaves a scalar field estimate to prove. Given that estimate and [the revealing rows](../estimates/GEOMETRIC-ROWS.md), all three costs enter [the stationary comparison](REFLECTION.md).


## 12. A single scalar row

Here is a direct proof from the column multipliers to the row used in [the two-pole argument](TWO-POLE-BARRIER.md). In this section the order of the arms is the one in Lean. With prior arms $a,b$ and posterior arms $A,B$ set
$$
 r(a,b,D)=b+a(1-b)D,\quad p=\frac{a(1-b)D}{r(a,b,D)},\quad
 q=\frac{(1-aD)b}{r(a,b,D)}.
$$
Take $W(u,v)=g(v)/u^{3/2}$ in survival coordinates, with $1\le g\le1.9$. Write $U=u'$, $D=1-v'Z$ and $\ell=B/r(A,B,U)$. Both placements have **the same right denominator** $r(A,B,U)$. The [two column factors](../../../../lean/lean-4.34.1/Response/SAT/GPolar.lean), added before integrating, are exactly
$$
 \frac{2\lambda Z\sqrt{AB}}{Q g(v') r(a,b,D)}
 \left[\ell^{3/2}g(q)+(1-\ell)^{3/2}\sqrt{1-B}\,g(p)\right].
$$
Zero posterior arms give zero contributions. As $B\le\ell\le1$, the bracket is convex in $\ell$. Its two endpoint values are bounded by
$$
 g(q)+1.073(1-\sqrt B)\max(g(p)-g(q),0).
$$
For the endpoint $\ell=B$ and $t=\sqrt B$, divide by $g(q)$. The ratio $g(p)/g(q)$ can be compared at $1$ and $1.9$ by linearity whenever it exceeds one. At $1.9$ the difference factors as
$$
 (1-t)(.0657-.9t+2.9t^2+1.9t^3).
$$
The cubic is nonnegative by completing squares, as checked by [the elementary endpoint proof](../../../../lean/lean-4.34.1/Response/SAT/GBow.lean). This avoids a separate numerical subdivision.

Call the resulting bracket bound times $\sqrt{AB}/r(a,b,D)$ the field $F(D)$. All expectations here use the original independent arm law. [Each nonnegative placement](../../../../lean/lean-4.34.1/Response/SAT/GSimple.lean) is bounded by the combined estimate. For fixed $v'$ an [integrable majorant](../../../../lean/lean-4.34.1/Response/SAT/GCost.lean) follows from $r(a,b,D)\ge b$ and the inverse arm moment. [Adding the two placements](../../../../lean/lean-4.34.1/Response/SAT/GSumTwo.lean) and [integrating first over the arms](../../../../lean/lean-4.34.1/Response/SAT/GPanel.lean) proves the budget provided
$$
 2\lambda E F(D)\le Qh(1-D)\quad(0<D\le1),\qquad
 E[Z h(yZ)]\le g(y)\quad(0\le y<1).
$$
For the [specified five fractions](../../../../lean/lean-4.34.1/Response/SAT/GLens.lean), write $g(y)=\sum_{n\ge0}g_n y^n$. Given positive upper bounds $b_n\ge E Z^{n+1}$, the polynomial $h(y)=\sum_{n<k}(g_n/b_n)y^n$ satisfies the second inequality by termwise comparison. [The resulting price theorem](../../../../lean/lean-4.34.1/Response/SAT/GAverage.lean) accepts the first inequality as its remaining moving row.

## 13. Splitting one arm by its moments

Let $M$ be the law of $(x,p)=(1-X_1X_2,1-P_1P_2)$ for two independent samples from the calibrated channel. For intensity $d\ge0$ define the [finite measure](../../../../lean/lean-4.34.1/Response/SAT/GBits.lean)
$$
 \eta(S)=\int_{x\in S}\frac{\sqrt p-p}{\sqrt x}\,dM(x,p),
 \qquad \kappa=2d\,\eta([0,1]).
$$
Regularity makes $x$ positive almost surely. Write $\star$ for the law of the product under a product measure. The [sum over nonempty layers](../../../../lean/lean-4.34.1/Response/SAT/GExtra.lean)
$$
 T=\sum_{j\ge1}\frac{d^j}{j!}\eta^{\star j}
$$
has mass $\exp(\kappa/2)-1$. This construction also covers zero intensity without division by the mass.

Draw $(a,A)$ from the Poisson arm and let $\pi$ denote its prior marginal. [The arm identity](../../../../lean/lean-4.34.1/Response/SAT/GArmSplit.lean) is an equality of measures
$$
 \mathbb E[(\sqrt A-A)\mathbf 1_{\{a\in\cdot\}}]
   = (a_0\,\pi(da_0))\star(\sqrt r\,T(dr)).
$$
Indeed, put $u_n=\mathbb E_M[\sqrt p\,x^n]$ and $v_n=\mathbb E_M[p\,x^n]$. The [Poisson moments](../../../../lean/lean-4.34.1/Response/SAT/GRooted.lean) on the left give $\exp(d(u_n-1))-\exp(d(v_n-1))$. Calibration gives the first factor on the right, and integrating $\sqrt x\,x^n$ against $\eta$ gives $u_n-v_n$. Thus the right side has moment $\exp(d(v_n-1))(\exp(d(u_n-v_n))-1)$. [Moment uniqueness on the unit interval](../../../../lean/lean-4.34.1/Response/SAT/GScalar.lean) proves the identity without choosing a conditional distribution.

For the five fractions [the pointwise discount](../../../../lean/lean-4.34.1/Response/SAT/GDiscount.lean) gives $\max(g(p)-g(q),0)\le g(p)-1-\beta B(p,q)$ when $0\le p,q<1$ and $p+q\le1$, with $B$ defined by `bump`.

## 14. The shared one-list price

To use that discount, write each square root as a paid part plus an
excess: $\sqrt A=A+(\sqrt A-A)$, and likewise for $B$. In the term
involving $1-\sqrt B$ only the second-arm excess survives. Thus we
need two functions of the prior arms:
$$
 f_i(a,b)=\frac{g(q)+i\cdot1.073\,[g(p)-1-\beta B(p,q)]}{b+a(1-b)D},
 \qquad i=0,1.
$$
Here $i=1$ means the second list is nonempty. Write $\Pi$ for the
extra measure $T$ of §13, $t=\Pi([0,1])$, and put
$$
 C_i(s,r)=E[a_0 b_0\sqrt{sr}\, f_i(a_0s,b_0r)]
$$
for independent baseline arms $a_0,b_0$. In the notation of
[XIV (6)](TWO-POLE-BARRIER.md#3-extra-arms-and-one-common-supremum),
$12.80036\sqrt D\,C_i(s,r)=F_i(r,sD)$: the order of the arms is reversed.

Apply §13 on both sides and [regroup the four independent
draws](../../../../lean/lean-4.34.1/Response/SAT/GShuffle.lean). The price before the
factor $2\lambda$ is bounded by
$$
 C_0(1,1)+\int[C_0(r,1)+C_1(1,r)]\,d\Pi(r)
          +\iint C_1(s,r)\,d\Pi(s)d\Pi(r).
$$
In particular, if the bracket is at most $x$ and the last integrand
at most $y$, this costs at most $C_0(1,1)+tx+t^2y$. The two terms
inside the bracket must be priced **together**, and no division by
$t$ is needed. [The Lean transfer](../../../../lean/lean-4.34.1/Response/SAT/GTwoLists.lean)
uses the prior inverse moment for integrability on the original law,
then transports integrability along with the weighted measure.

Below the $D$ grid one may instead [charge the square of the
density](../../../../lean/lean-4.34.1/Response/SAT/GFlatCap.lean) directly to the ordinary
scalar inverse moment. [The two-arm theorem](../../../../lean/lean-4.34.1/Response/SAT/GTwoArms.lean)
allows either test for each $D$. At the selected root, the scalar cap
and the entire reference side are now discharged. Only the central
moving comparison in the [revised finite check](GRAM-ROWS.md) still
requires a Lean proof in this price argument.


## 15. One change of coordinates for the two price tests

We explain why the same scalar comparison suffices for both the
reference test and the moving test. Let $a$ be a positive survival
at most one and $p=1-a$. Its logarithmic Gram vector is
$v(p)=(p^j/\sqrt j)_{j\ge1}$. For two laws of $a$ let $\delta$
be the distance between their mean vectors. We use laws with
integrable reciprocal, which suffices for these means to exist.

**Recenter before estimating.** For $|c|<1$ let
$\phi_c(p)=(c-p)/(1-cp)$. The map
$v(p)\mapsto v(\phi_c(p))-v(c)$ extends linearly to an isometry
because
$$
 1-\phi_c(p)\phi_c(q)=\frac{(1-c^2)(1-pq)}{(1-cp)(1-cq)}.
$$
Taking minus the logarithm and centering cancels the one-variable
terms exactly. Thus the change in the expected $j$th power of
$\phi_c$ is at most $\sqrt j\,\delta$, in particular at most
$j\delta$. For $|u|+|w|\le1$ the binomial expansion gives
$$
 \left|\Delta E\,(u+w\phi_c(p))^j\right|
 \le j|w|\delta.
$$
Here $j=0$ gives zero separately. The [Lean isometry and test](../../../../lean/lean-4.34.1/Response/SAT/GIsometry.lean)
keep the factor $|w|$: it cancels the apparently singular prefactors
below. The moving probe (1) in [GRAM-ROWS](GRAM-ROWS.md), at fixed $b$,
has precisely the form $\tau(1+\phi_c(p))$, with
$c=r(1-Db)/(Db+r(1-Db))$ and
$\tau=\sqrt{rD}\,b/(Db+2r(1-Db))\le1$; use the degree-one bound directly
on the nonconstant term.

**Reference test.** Draw $a,b$ independently from the same law. For
$0<t<1$ put
$$
 A=a+(1-a)tb,\qquad q=\frac{a(1-tb)}A,\qquad
 f_i=\frac{ab}A q^i.
$$
At fixed $b$ take $c=1-tb$. Then $q=c(1+\phi_c(1-a))/(1+c)$
and $f_i=(b/c)q^{i+1}$. The first replacement costs at most
$(i+1)b\delta/(1+c)$. At fixed $a$ put
$$
 c=\frac{(1-a)t}{a+(1-a)t},\qquad
 \tau=\frac{t}{a+2(1-a)t}.
$$
Now $q=1-\tau(1+\phi_c(1-b))$ and $f_i=(a/t)(q^i-q^{i+1})$.
Since $0\le\tau\le1$ and $a\tau/t\le1$, this costs at most
$(2i+1)\delta$. At $t=0$ simply use $f_i=b$. Thus
[the total price of replacement](../../../../lean/lean-4.34.1/Response/SAT/GTurn.lean)
is at most $(3i+2)\delta$ uniformly in the probe.

Take the probes $t=.92,.68,.35,0$ with respective weights
$.3095,.4971,.1888,.0046$, and denote their averages of $E f_i$
and $(1-t)^i$ by $I_i$ and $w_i$. The reference target is
$2\lambda E[X^{i+1}]I_i\le .9036w_i$, where $X$ has the selected
scalar prior. Use the same [84-atom law](../../../../lean/lean-4.34.1/Response/SATModel/UniformArm.lean)
as for the scalar fixed point, so $\delta\le7.1\cdot10^{-6}$.
For $i=0,\ldots,12$ the [integer check](../../../../lean/lean-4.34.1/Response/SAT/GSurplusData.lean)
and [its interpretation](../../../../lean/lean-4.34.1/Response/SAT/GSurplus.lean)
use $12.80036$ for the rate, the upper orbit anchors for the moments,
and the larger replacement budget $3.9(i+1)\delta$.
On the last row use $.0046$ instead of $w_{12}$; it is a lower bound
for every $w_i$. Both factors $E[X^{i+1}]$ and $I_i$ decrease, so that
row covers the whole tail. This proves [both reference inequalities](../../../../lean/lean-4.34.1/Response/SAT/GReference.lean)
at the selected prior for any calibrated disclosure. No separate
62-atom approximation is needed **in the reference price proof**.

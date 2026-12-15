# A positive one-spine test for a strict increase in split value

**Abstraction II.** This continues [Weak Split](WEAK-SPLIT.md) (WS), including its assumptions in §3. The objective is **the single-cut coefficient** $\Phi$, at a fixed stationary scalar marginal $\pi$, not the finite-spread objective. A local maximum below means local for weak convergence of martingale couplings; the proof also applies to total-variation local maxima.

**Result.** At a locally optimal cut, no attainable infinitesimal change can expand in the explicit metric (1). To propagate a change one need only follow a *single* path with positive weights (5), also at an interior posterior. At full information all posterior threshold coordinates use one and the same scalar kernel, matching South's independent $J=1$ calculation. This is a way of rejecting candidate optimizers, not a sufficiency criterion.

## 1. Contractivity at a local maximum

Use WS (4)–(5), with $m=m(\gamma)$ the joint moments $E[P^s X^t]$, $s\ge2,t\ge0$. Put
$$
 [h,k]_m=\sum_{s,t}m_{s,t}h_{s,t}k_{s,t}/[s(s-1)],\qquad
 \|h\|_m^2=[h,h]_m.                                                \tag{1}
$$
The only stationary scalar law supported on zero gives a singleton channel space, hence no directions; otherwise all the weights in (1) are positive. Use $\|\cdot\|_*$ for the same norm omitting $m$. At a local maximum $\gamma$, stationarity $\mathscr T\gamma=\gamma$ follows even without iterating: differentiate along the input segment towards $\mathscr T\gamma$ in WS (5). The derivative is $4\lambda\sum m_{s,t}(q_{s,t}-m_{s,t})^2/[s(s-1)]$. A nonzero scalar marginal gives positive $m_{s,t}$ by conditional Jensen.

Choose any other admissible channel $\beta$. Starting from $\gamma_0(a)=(1-a)\gamma+a\beta$, put $\gamma_j(a)=\mathscr T^j\gamma_0(a)$ for $j\ge0$ and $0\le a\le1$. Let $h_j=\partial_a m(\gamma_j(a))|_{0+}$. Then
$$
 \boxed{\qquad\|h_{j+1}\|_m\le\|h_j\|_m,\quad j\ge0.\qquad}         \tag{2}
$$
In particular a strict increase at **any** finite step rejects even local optimality. $h_0=m(\beta)-m(\gamma)$; the test does not require this to be a two-sided feasible direction.

**Regularity.** For each fixed number of iterations, unfold a finite-depth Poisson tree with $N$ boundary inputs. Its arities and initial scalar priors are sampled first. Each boundary either uses the old or the alternate channel. For every fixed pattern, all tilts integrate to one given this scalar tree: use independence on disjoint subtrees and WS (4). Thus the output is a mixture with ordinary Bernoulli($a$) pattern weights. Its scalar projection is the same for every pattern conditional on the tree. A first or second derivative of the mixture has conditional total variation bounded respectively by $2N$ and $4N^2$ in absolute-mass convention, by distinguishing one or two slots in the product weights. The same argument works for a segment joining two of these finite trees with a randomized choice of tree below each initial input. Taylor estimates in total variation follow since all polynomial moments of $N$ are finite.

For the norm $\|\cdot\|_*$, bound the absolute derivative of a moment by $E[2N X_{\rm out}^t]$, and similarly with $4N^2$ for second derivatives. Its square is bounded by $4E[N^2]E[X_{\rm out}^{2t}]$. Summing gives a finite bound by $E_\pi(1-X)^{-1}<\infty$. These estimates justify differentiating moments, uniformly on each such segment; they also bound individual coefficient errors uniformly. In particular at $a=0$ a first derivative is the sum of single changed leaves, and linearity holds for signed combinations. A segment between $\gamma_i(a)$ and $\gamma_j(a)$ with mixing weight $v$ has first moment-array perturbation $a((1-v)h_i+v h_j)$ and updated perturbation $a((1-v)h_{i+1}+v h_{j+1})$, up to $O(a^2)$ in $\|\cdot\|_*$ and uniformly in $v$. Here “first” denotes first order in $a$, not the coordinate $s=1$.

**Proof of (2).** Write $L h_i=h_{i+1}$ for the single-changed-child derivative. It is well-defined on these signed differences: their conditional masses and first moments vanish, and the remaining moments determine the signed law. From WS (5), along any segment of channels with moment velocity $k$,
$$
                 \dot\Phi=4\lambda[q-m,k]_m.                       \tag{3}
$$
Here $q$ denotes the updated moment array at the current point. The remainder is quadratic in the segment displacement. The segment derivative is continuous by the preceding estimates or finite-tree approximation.

Integrate (3) along the segment from $\gamma$ to $\gamma_i(a)$:
$$
 \Phi(\gamma_i(a))-\Phi(\gamma)
    =2\lambda a^2[(L-I)h_i,h_i]_m+o(a^2).
$$
Consequently $[Lh_i,h_i]_m\le\|h_i\|_m^2$ at a local maximum. Integration along the third side from $\gamma_i(a)$ to $\gamma_j(a)$ and subtraction of these expansions gives $[L h_i,h_j]_m=[Lh_j,h_i]_m$. More explicitly, dividing the third-side integral by $2\lambda a^2$ gives $[(L-I)(h_i+h_j),h_j-h_i]_m$ in the limit. The same computations apply at any stationary channel for the symmetry part.

The bilinear form $[Lh,k]_m$ is positive semidefinite on their span. Indeed adding the WS (5) formulas in the two directions for channels with arrays $m,m'$ and outputs $q,q'$ yields $\sum ((m')^2-m^2)(q'-q)/[s(s-1)]\ge0$ by the two nonnegative remainders. Take the channels to be two convex mixtures of the $\gamma_j(a)$ and $\gamma$; their first-order difference can realize any finite signed combination $h$, up to a common positive scaling. Divide by $a^2$ and let $a$ decrease to zero. This gives $[h,Lh]_m\ge0$. Cauchy–Schwarz for that form, with the two one-sided local inequalities, gives
$$
 \|h_{i+1}\|_m^4=[L h_i,h_{i+1}]_m^2
 \le [L h_i,h_i]_m[L h_{i+1},h_{i+1}]_m
 \le \|h_i\|_m^2\|h_{i+1}\|_m^2 .
$$
This covers zero directions too.

## 2. A positive path formula

Write a signed first-order change as $\pi(dx)\delta_x(dp)$, annihilating $1,p$ on almost every fiber. Its integrated tail, or call, is
$$
 H(dx,dr)=\pi(dx)\,dr\int(p-r)_+\,\delta_x(dp),\quad 0<r<1.
$$
It is nonnegative for an information increase in conditional convex order and nonpositive in the reverse direction. The identity $p^s=s(s-1)\int_0^1 r^{s-2}(p-r)_+\,dr$ gives $h_{s,t}=s(s-1)\int x^t r^{s-2}dH$. For changes of one sign the metric is therefore integration against the **positive** kernel
$$
 [h,k]_m=\iint E_{(Z,Q)\sim\gamma}
          \frac{2Q^2}{(1-xyZ)(1-rwQ)^3}\,H(dx,dr)K(dy,dw).          \tag{4}
$$
For nonnegative measures use Tonelli; for signed data the moment form (1) suffices. In particular $\|h\|_m\ge\sqrt{2E Q^2}\,\|H\|_{\rm mass}$ when $H$ has one sign.

Draw the old star as in WS (4), keeping both orientations. Write $U,V$ for its prior probabilities of positive and negative hits conditional on survival, $C=1-U-V$. Under the old tilt let $u,v$ denote the two posterior probabilities, $c=1-u-v$. Draw an independent sibling $(b,B)$ with **prior** $b$ and **posterior** $B$ from $\gamma$. For a marked prior $x$ and threshold $r$ define
$$
 \begin{array}{ll}
 x_+=(U+xbC)/(1-xbV),& r_+=(u+rBc)/(1-rBv),\\
 x_-=(1-xb)V/(1-xbV),& r_-=(1-rB)v/(1-rBv),\\
 D_+=B(1-u)(1-v),&D_-=Bv(1-v).
 \end{array}
$$
The change after one update is exactly $H\mathcal K$ where
$$
 \boxed{\quad\mathcal K((x,r),\cdot)=
  2\lambda\, E\sum_{\sigma\in\{+,-\}}
    \frac{D_\sigma^2}{(1-xbV)(1-rBv)^3}
            \delta_{(x_\sigma,r_\sigma)}(\cdot).\quad}             \tag{5}
$$
This is a positive kernel, not necessarily stochastic. The old environment and sibling are averaged together, not separately resampled at the two ends.

**Proof.** Differentiate one input; Poisson marking gives intensity $2\lambda$ for the two choices in an inserted pair at each sign. Exchange signs for a negative insertion. Relative to the old tilted law and independent new reports $p,B$, the tilt ratio is $(1-pBv)/(1-xbV)$. At threshold $z$ the positive-part numerators for the new oriented outputs are
$$
                (u-z+pB(c+zv))_+,\quad
                (v-z-pBv(1-z))_+ .
$$
A hinge of nonzero slope integrated against $\delta_x$ is its absolute slope times the call at its kink, irrespective of orientation, since affine functions integrate to zero. If the kink lies outside $(0,1)$ there is no contribution. Substituting $z=r_\sigma$ into each branch gives absolute slope $D_\sigma/(1-rBv)$ and Jacobian $D_\sigma/(1-rBv)^2$, proving (5). Conditional expectations of bounded output tests are finite by the marked-tree argument. For one-sign calls use nonnegative integration; for a general allowed signed perturbation, positive and negative parts of the hinge differences are integrable by bounding the tilted test by its tilted mass against total variation of the changed child, using the finite-tree pattern bound in §1.

**Boundaries.** The prior denominator is positive since $x<1$. The threshold variable is integrated on the open interval, never at the endpoint $r=1$. When $D_\sigma=0$ the fractional map is constant on the live inputs, and after multiplying back by the likelihood the hinge is affine. Its contribution is zero, even if $p=1$ is a killed input: the numerator then vanishes there. Do not assign a delta mass at a constant output. Otherwise the fractional map is strictly monotone and maps interior thresholds into interior thresholds. No absolute continuity of the reports or scalar priors is required.

For instance, if $H$ has one sign, charges a set $S$ and $\inf_{z\in S}\mathcal K^d(z,S)>1$ for some finite $d$, then the candidate is not locally optimal: the restricted path mass grows geometrically, contradicting (2) and (4). More generally it suffices to have a bounded nonnegative test $f$ charged by $|H|$ with $\mathcal K^d f\ge(1+\eta) f$ for $\eta>0$. It is not enough for a single unweighted row sum to exceed one.

## 3. The fully revealed endpoint and a check at both ends

When $P\in\{0,1\}$ only the old star's free state and a hitting sibling contribute. The free probability is $C$ and the sibling hits with probability $b$. Only the positive branch survives and $r_+=r$. Thus (5) is the identity on the threshold times
$$
  K(x,dy)=2\lambda\,E\left[\frac{bC}{1-xbV}
                 \delta_{(U+xbC)/(1-xbV)}(dy)\right].              \tag{6}
$$
Take $L=U/C,R=V/C$ (the finite star has $C>0$ a.s.). For $0\le z<1$,
$$
 \int\frac{K(x,dy)}{1-zy}
   =2\lambda E\frac{b}{1+L+R-xbR-zL-zxb}.
$$
In particular the coefficient of $x^j z^i$ equals $2\lambda E b^{j+1}$ times the coefficient of $p^j z^i$ in $E(1+L+R-pR-zL-zp)^{-1}$. This is South's independently derived $J=1$ scalar matrix. The reduction holds for every posterior threshold, not only an erasure family.

**Numerical diagnostic, not a certificate.** The [script] (check_spine.py, earlier work) takes a scalar population at $\alpha=4.2667842940245$. It checks only the direction towards the opposite pure endpoint, using the Rayleigh ratio $[h,Lh]_m/[h,h]_m$. For the uninformative base the 30-round mean of this ratio was about 0.876, and for the fully revealed base about 0.907 (40,000 samples per round, seed 1213, NumPy 2.3.5). Neither direction rejected the corresponding endpoint. These are dependent rounds with approximate stationarity and no rigorous bound on errors. They are not norm estimates or proofs of stability.

For the calculation, let $H_0(a)=a+(1-a)\log(1-a)=\sum_{s\ge2}a^s/(s(s-1))$. Under a scalar prior $y$, the full-minus-null perturbation places mass $y$ at one and $1-y$ at zero and subtracts a point at $y$. Against a second argument $t$ and baseline posterior $z$ this yields $y H_0(zt)-H_0(zyt)$; sum the prior powers geometrically. At the null endpoint the varied input of prior $r$ is replaced by 0 or 1 with the likelihood ratio in §2, giving the two orientation terms. At full reveal the baseline $z$ is binary and only its one-atom contributes, with probability its prior. Use (6) for the other varied site. The sign of the full-minus-null direction is reversed at the full endpoint and cancels between its two occurrences.

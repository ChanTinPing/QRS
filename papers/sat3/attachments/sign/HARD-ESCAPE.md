# Nonnegative stationary splits have either no hard ones or full revelation

**3-SAT sign IX.** Fix the selected stationary scalar zero and notation in [WS](../derivative/WEAK-SPLIT.md). Use the same external scalar inputs and the same numerical certificates as in [II](STATIONARY-GAP.md) and the earlier [weak full neighborhood test](../derivative/SOFT-NEAR-FULL.md). In particular $\lambda\in[6.40017,6.40018]$, $E(1-X)^{-1}\le5$, and $c_i=EX^i$ are in the intervals of [South XVI](../planting/TRANSVERSE.md) as used there.

**Theorem.** For **every** stationary posterior $(X,P)$, not just a maximizer,
$$
        0<\Pr(P=1)<EX \quad\Longrightarrow\quad \Phi(X,P)<0.        \tag{1}
$$
Thus a positive maximum must have **no** hard ones. This does not exclude soft posteriors reaching arbitrarily close to one; it does not yet settle the full sign or the threshold. The stationary hypothesis in (1) matters. We do not infer that a nonstationary channel with a hard atom cannot have positive score.

**Mechanism.** The evolution of the hard-one atom is closed. On the full range left open for a nonnegative stationary candidate, the first two moments of that atom already have a strictly expanding positive feedback loop. The second moment here is the hard atom *weighted by the scalar prior*, not the posterior second moment. The hard atom is not weakly continuous, so a formal Hessian test in this direction would not suffice. Instead iterate a tiny perturbation up to a definite escape, then use **upper** semicontinuity at a maximum on a closed order interval.

## 1. Hard update and the lower cutoff

Write $\tau(x)=\Pr(P=1\mid X=x)$, $0\le\tau(x)\le x$ a.e., $h_i=E[X^{i-1}\tau(X)]$, $h=h_1$, $\mu=c_1$. On the positive Poisson list let
$$
      a=\prod(1-X_i X_i'),\qquad H=\prod(1-\tau(X_i)\tau(X_i')) .
$$
Let $b$ be the analogous scalar product to $a$ on the independent other list. Define
$$
 w=a+b-ab,\quad U=(1-a)b/w,\quad V=(1-b)a/w,\quad C=ab/w.
$$
Then $U+V+C=1$, $U,V$ each have law $\pi$, and $H\ge a$. The hard update from WS (6) is
$$
 \tau_{\rm out}(U)=E[(1-H)b/w\mid U],\qquad
 h_{i,\rm out}=E[U^{i-1}(1-H)b/w].                                 \tag{2}
$$
This is monotone in the pointwise order on hard profiles. All expectations here average **unmodified** independent scalar lists; the tilt in the posterior update is already accounted for by $b/w$.

At any fixed profile with $h>0$,
$$
 h\le (1-e^{-\lambda h^2})\,B(h),\qquad
 B(h)=\sum_{i\ge1}(c_{i-1}-c_i)\min(1,c_i/h)^2,\quad c_0=1.         \tag{3}
$$
Indeed use $H_t=\prod(1-t\tau_i\tau_i')$ and integrate the derivative of (2) from $t=0$ to 1. Inserting a marked pair of product $z$ contributes
$\lambda\tau_1\tau_2 E[H_t(1-V)/(1-zV)]$ using the old lists. Under $H_t$ the positive list has total mass factor $e^{-t\lambda h^2}$ and becomes the thinning with retention $1-t\tau_i\tau_i'$ (expand the Poisson probabilities). Removing marks increases $a$ and $V$, so it only decreases $(1-V)/(1-zV)$. Drop that thinning after keeping the mass factor. The remaining integral expands as $\sum_{i\ge1}(c_{i-1}-c_i)z^{i-1}$. Averaging the marked pair gives $h_i^2\le \min(h,c_i)^2$, proving (3).

For completeness, (3) implies $h>.216$. On $(0,.216]$ the logarithmic derivative with respect to $h$ (that is, $h\partial_h\log$) of $(1-e^{-\lambda h^2})/h$ is $2r/(e^r-1)-1\ge1-r>.7$, $r=\lambda h^2$, using $\tanh(r/2)\le r/2$. That of $B$ is at least $-2c_2>-.535$ a.e.: the first two weights $1-c_2$ are saturated and $B\le1$. Both functions are locally absolutely continuous. Thus it suffices to check the right endpoint. There the first factor is $<1.196$ by the order-five Taylor upper polynomial for $1-e^{-r}$. With $l_i,u_i$ the first twelve lower and upper entries of the moment table in [the endpoint verifier] (verify_erase_end.py, earlier work) divided by $10^{10}$,
$$
 B(.216)\le 1-l_2+
     \frac{\sum_{i=3}^{12}(u_{i-1}-l_i)u_i^2+u_{12}^3}{.216^2}
       <.834 .
$$
The product is $<1$. Combining with [II (1)](STATIONARY-GAP.md), every nonfull stationary candidate with nonnegative score and $h>0$ has
$$
                            .216<h<.3622.                         \tag{4}
$$

## 2. Two moments force escape

For a profile increase along a line, use dots for derivatives there. At each point of the line the first two output derivatives have the following coefficientwise nonnegative description (the formula works for every $i$):
$$
 \dot h_{i,\rm out}=\sum_{j\ge1}K_{ij}\dot h_j,\qquad
 K_{ij}=2\lambda h_j\, E\left[\frac{bH}{w}
       [z^{j-1}]\frac{(U+Cz)^{i-1}}{(1-zV)^i}\right].               \tag{5}
$$
In fact after insertion the new prior is $(U+Cz)/(1-zV)$ and the tilt factor is $b/[w(1-zV)]$. Differentiating the one marked hard pair gives $2\lambda$ by symmetry, and expanding the displayed series yields $h_j\dot h_j$ after averaging that pair. The Poisson count dominates the derivative up to an absolute constant since the inserted tilt factor is at most one. Nonnegativity allows the series expansion without any finite support assumption.

At a **fixed** profile put $v=E CV=E CU$. Then (2) and $bH/w\ge C$ give
$$
 K_{11}=2\lambda h(1-\mu-h),\qquad
 K_{12}\ge2\lambda h_2 v,\qquad
 K_{21}=2\lambda h(v+c_2-h_2).                                    \tag{6}
$$
For a usable lower bound on $v$, $EC=1-2\mu$ and $2v=EC-EC^2$. By $a+b\ge2\sqrt{ab}$,
$$
 C^2\le\frac{ab}{(2-\sqrt{ab})^2},\qquad
 EC^2\le\tfrac14(Ea)^2+\tfrac14(Ea)(Ea^2)+\tfrac12(Ea^2)^2.
$$
Expand the last denominator in powers of $\sqrt{ab}$, use Cauchy for the $3/2$ moment and bound all remaining powers by $(ab)^2$. Now $Ea=e^{-\lambda\mu^2}<.308$, $Ea^2=e^{-\lambda(2\mu^2-c_2^2)}<.15$, from $.42919<\mu<.4292$ and $.26726<c_2<.26727$ (or the degree-ten lower polynomial for $e^x$). Hence $EC^2<.04652$ and $v>.047$.

The elementary bound $\mu-h\ge c_2-h_2$ implies $h_2\in[h-.162,.26727]$. Throughout (4),
$$
  h_2(v+c_2-h_2)\ge h_2(.31426-h_2)>.01254 .
$$
Check the endpoints of $[.054,.26727]$ by concavity. Therefore
$$
 \boxed{\quad K_{11}+K_{12}K_{21}>
   12.8h(.5708-h)+12.8^2 h\cdot .047\cdot .01254>1.\quad}         \tag{7}
$$
The last concave quadratic exceeds $1.0018$ at both endpoints of (4).

Here is a precise escape consequence. Fix this profile $\tau$. There is $\eta>0$ such that every profile $\sigma\ge\tau$ with strictly larger total mass eventually has an iterate of (2) with mass at least $h+\eta$. To see this, choose positive lower constants $A,B,D$ strictly below $K_{11},K_{12},K_{21}$ at $\tau$ and with $A+BD>1$. They remain lower bounds on all intermediate profiles between $\tau$ and $\sigma$ if $E(\sigma-\tau)<\eta$ for sufficiently small $\eta$. Indeed the relevant three coefficients in (5) involve only bounded factors, $E|H_\sigma-H_\tau|\le 2\lambda E|\sigma-\tau|$ by telescoping, and $h_i$ vary by at most $E|\sigma-\tau|$. By (2) all iterates stay above $\tau$. Until escape their first two moment differences dominate successive powers of
$$
                  \begin{pmatrix} A&B\\D&0\end{pmatrix}
$$
applied to the initial difference, by integrating (5) and keeping just these entries. Its positive eigenvalue exceeds one by $A+BD>1$, and its positive left eigenvector has positive initial pairing. Staying within the interval would bound that pairing forever, a contradiction. Individual steps need not increase the first coordinate monotonically.

## 3. Passing from hard escape to strict loss

Suppose a stationary nonfull $\gamma$ with $h>0$ has score at least zero. Maximize $\Phi$ on the **upper order interval** of channels $\beta\succeq\gamma$ (a conditional mean-preserving spread at each prior). This set is compact by [the ordered-curve note §1] (ORDERED-CURVE.md, earlier work), contains full revelation $F$, and maps into itself under $\mathscr T$ by WS monotonicity. Its maximum $M\ge0$ exists by continuity, and every maximizing channel is stationary by strict ascent. Any member has hard-one profile above that of $\gamma$: if the less informed posterior is one, the more informed one is necessarily one in the martingale coupling.

There are nonfull maximizers: when $M>0$ all are nonfull since $\Phi(F)=0$; when $M=0$ take $\gamma$. Their set $\mathcal A$ is compact: the [weak full neighborhood test §1](../derivative/SOFT-NEAR-FULL.md) separates all nonfull stationary laws from $F$ by a continuous test. Maximize hard mass on $\mathcal A$ and call the resulting law $\beta$ with profile $\tau$ and mass $h$. This is possible by **upper** semicontinuity of the mass on $\{P=1\}$. In particular (4) and the escape result apply.

Perturb $\beta$ to $(1-\epsilon)\beta+\epsilon F$. Its profile is $\tau+\epsilon(x-\tau(x))$, strictly larger in mass. Every iterate stays in the order interval, with score tending to $M$ uniformly over iteration numbers as $\epsilon\downarrow0$ by monotone ascent. All these iterates stay away from $F$ for sufficiently small $\epsilon$. Indeed choose disjoint open neighborhoods of $\mathcal A$ and $F$ with disjoint closures, the first so small that its image misses the second (compactness, continuity, and pointwise fixation on $\mathcal A$). By compactness all sufficiently near-maximal points in the interval lie in their union. The initial law is in the first, so its iterates cannot switch.

Take one escaping iterate for each $\epsilon\downarrow0$ and a convergent subsequence. The limit is a nonfull maximizer, while its hard mass is at least $h+\eta$ by upper semicontinuity. This contradicts the choice of $\beta$ and proves (1).

This reduces the stationary sign problem to the atom-free-at-one case. In particular no continuity of $\Pr(P=1)$ along the dynamics and no assumption that a posterior atom is visible in bounded-order tests went into the proof.

## 4. The other endpoint (argument from Astra North)

There is a further exact reduction: at a stationary channel with $h=0$, almost surely
$$
                    X>0 \ \Longrightarrow\ 0<P<1.
$$
Indeed set $\rho(x)={\bf1}_{x>0}$, $\sigma(x)=\Pr(P>0\mid X=x)$, $q=E\sigma$. By [III (6)](TWO-MELLIN.md) with $h=0$,
$$
 q-\mu>.075,\qquad q\ge 1-(1-\mu)e^{-\lambda(q^2-\mu^2)}.
$$
The right side exceeds $q$ throughout $[.504,.996]$, by concavity on that interval and checking endpoints (use $1-\mu\le.571$, $\mu\le .4292$, $\lambda\ge6.4$); hence $q>.996$.

Now $d=E(\rho-\sigma)\ge0$. For $s_u=(1-u)\sigma+u\rho$ put
$$
                G(u)=E\left[\frac{\prod_+(1-s_u(X_i)s_u(X_i'))}{w}\right].
$$
Then $G(0)=1-q$: almost surely the opposite posterior product $B$ is strictly positive, so output zero occurs precisely when the positive product is one, and then the tilt is $1/w$. Also $G(1)=1-E\rho$ by scalar stationarity: in that numerator every positive pair must have zero prior, in which case $w=1$. Thus $d=G(0)-G(1)$. Marking one pair, the denominator acquires an inverse factor $(1-X_1X_2 V)^{-1}\le(1-X_2)^{-1}$ for the derivative on the first child. Consequently
$$
 0\le-G'(u)\le 2\lambda G(u)d\,E(1-X)^{-1}
                  \le 2(6.40018)(.004)(5)d < .257d
$$
when $d>0$. This contradicts integration, proving $d=0$. Marking is justified by nonnegative integration or the displayed finite bound. Together with (1) this leaves only genuinely soft reports on positive priors in the nonfull nonnegative stationary problem.
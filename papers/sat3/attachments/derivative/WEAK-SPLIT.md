# Compressing a narrow band of survey rates to one posterior channel

**QRS abstraction, internal proof draft.** Numerous levels can carry different information even when their rates are almost equal. We show that the *best first-order value*, not the joint information, can always be obtained by one split. The remainder is uniform even as the number of levels grows. In the 3-SAT hard hierarchy the optimization then uses only a martingale pair of probabilities. Its posterior recursion strictly increases the first-order score until stationary (in the sense of a strict one-step comparison, not a finite stopping claim).

This extends the equal-rate question behind [South VIII] (THREE-MARKED-PAIRS.md, earlier work). The existing layerwise entropy derivative is not a new claim here. New ingredients of this note are a depth-uniform collapse of a whole *band* at first order, and the stationary posterior reduction in §§3–5. We make no priority or global one-layer optimality claim.

## 1. A uniform expansion for an arbitrary experiment

Condition on any root data. Let $0\le W\le1$ be terminal compatibility on a probability space with an increasing filtration $\mathcal F_0,\ldots,\mathcal F_d$, trivial at zero and revealing $W$ at the end. Write $w_i=E[W\mid\mathcal F_i]$, $z=EW>0$, $L=-\log z$. For $a_i\ge0$, $\sum_{i=1}^d a_i=\epsilon\le1/4$, set
$$
 u_d=W,\qquad
 u_{i-1}=E[u_i^{\exp(-a_i)}\mid\mathcal F_{i-1}],
 \qquad C=-e^\epsilon\log u_0.
$$
Then, with an absolute implied constant,
$$
 C=L+\sum_{i=1}^d a_i I_i+O(\epsilon^2(1+L)^2),\qquad
 I_i=E[(w_i/z)\log(w_i/z)]\in[0,L].                       \tag{1}
$$
Use $0\log 0=0$. The logarithmic rate gaps are indexed from outside to inside. In the inside-first notation of [Hard Forests](../planting/HARD-FORESTS.md) the innermost rate is normalized to one; $a_i=\log(y_{l-i}/y_{l-i+1})$ for $1\le i<l$. Here $W$ is compatibility after averaging the innermost Bernoulli leaves; there is no extra fractional power at the leaves.

**Proof.** Jensen and induction give $w_i\le u_i\le w_i^{e^{-\epsilon}}$. The root therefore satisfies $0\le C-L\le(e^\epsilon-1)L$. This and $0\le I_i\le L$ suffice if $\epsilon L>1$. Otherwise put $h(u)=-u\log u$, so
$$
 u_0-z=\sum_i \int_0^{a_i} E h(u_i^{e^{-t}})\,dt .
$$
Every argument in the integrand is between $w_i$ and $w_i^{e^{-\epsilon}}$ (use only the gaps strictly inside $i$ when bounding $u_i$). With $r=-\log w_i$, differentiating $s e^{-s}$ gives
$$
 |h(u_i^{e^{-t}})-h(w_i)|\le\epsilon (1+r)^2 w_i e^{\epsilon r}.
$$
Both sides are zero at $w_i=0$. Under density $w_i/z$, the upper tail of $r-L$ at $t\ge0$ is at most $e^{-t}$, by bounding $w_i$ on that event. Thus the expectation of the right side is $O(z\epsilon (1+L)^2)$ when $\epsilon L\le1$. Since $E h(w_i)/z=L-I_i$, this yields
$$
 (u_0-z)/z=\sum_i a_i (L-I_i)+O(\epsilon^2(1+L)^2).
$$
The left side is nonnegative and at most $e^{\epsilon L}-1=O(\epsilon L)$. Expanding the root logarithm and its prefactor proves (1). Neither the support of a conditional law nor the number of cuts enters the constant.

## 2. Optimizing the split

Take any fixed finite signed sum of root-averaged costs of this kind with integrable $(1+L)^2$. Suppose each experiment is built from independent copies of a site with prescribed root variable $X$ and a Bernoulli terminal state of conditional mean $X$; extra instance data are frozen before the copies are drawn. Copies use independent filtrations conditional on the instance and their roots. Compatibility of a configuration of Bernoulli states can be any function taking values in $[0,1]$. Its conditional expectation at a cut is its multilinear extension $W(P_1,\ldots,P_m)$ in the separate posterior means at that cut. We now use $W$ for this extension and $z=W(X_1,\ldots,X_m)$. Random finite arity is permitted.

In each cut the one-site joint law $\gamma$ of $(X,P)$ obeys
$$
     0\le X,P\le1,\qquad E[P\mid X]=X .                       \tag{2}
$$
Allow extra root labels by retaining them in $X$ if compatibility depends on them; (2) then uses the Bernoulli prior specified by the label. For the scalar setting below no extra labels are needed. Let $\Phi(\gamma)$ be the same signed combination of the expected cut entropies $E[(W(P)/z)\log(W(P)/z)]$. For a fixed root law and total spread $\epsilon$,
$$
 \boxed{\quad\sup_{\rm all\ finite\ hierarchies} F
           = F_0+\epsilon\sup_{\gamma\ {\rm satisfying}\ (2)}\Phi(\gamma)
                      +O(\epsilon^2).\quad}                    \tag{3}
$$
The constant depends only on the absolute coefficients times the baseline log-square moments. Indeed, (1) is a positive weighted sum of the individual cut scores plus the error, giving the upper bound. For the reverse direction use a single split, sampling $P$ conditional on $X$, then the Bernoulli state conditional on $P$. A random distribution of distributions with a given scalar mean can be mixed conditionally on that mean: its further details do not enter this first-order score. The same argument works with finite alphabets using posterior probability vectors.

Equation (3) permits $d=d(\epsilon)$ arbitrarily large. A literal telescoping argument that treats subsequent cuts as fresh base trials would not by itself give this. The baseline is common to the entire band. It is essential that the aggregate spread be small, rather than just the mesh.

## 3. Specialization to random 3-SAT

Use the [one-literal formulas] (ONE-LITERAL-BUDGET.md, earlier work), $\lambda=3\alpha/2>0$. The two signed lists contain independent Poisson($\lambda$) numbers of pairs. With a vector of inputs $p$ define
$$
 A(p)=\prod_{+}(1-p_i p_j),\quad B(p)=\prod_{-}(1-p_i p_j),\quad
 W_v=A+B-AB,\quad W_c=1-p_1p_2p_3,\quad
 g(p)=(1-A)B/W_v .
$$
Set $g=0$ where $W_v=0$. Thus $g$ is the probability of a positive-side hit and no negative-side hit conditional on compatibility. Sign interchange leaves the averaged law unchanged. In (3) take the vertex minus $2\alpha$ times the clause, using the same coefficients for $\Phi$. Then $\Phi$ at $P=X$ is zero and at $P\in\{0,1\}$ is $F_0$. These are the two ways to hide an effective scalar layer in a two-layer system. At a critical scalar trial both give zero.

Fix a one-layer stationary marginal $\pi$ on $[0,1)$, i.e. $g(X)$ for iid inputs of law $\pi$ and random lists has law $\pi$. Assume $E_\pi(1-X)^{-1}<\infty$; this holds for the eligible nonnegative-score hard fixed points by [HF §4](../planting/HARD-FORESTS.md). It implies the baseline log-square bounds since $-\log W_v$ is bounded by a Poisson sum of $-\log(1-X)$ and $-\log W_c$ by one such cost. The order of optimization here fixes $\pi$ before splitting.

For $\gamma$ as in (2), first draw the lists and all $X_i$, then independently draw the $P_i$ conditionally on the $X_i$ and **reweight just this latter experiment** by $W_v(P)/W_v(X)$. Define
$$
             \mathscr T\gamma=\mathcal L(g(X),g(P))               \tag{4}
$$
under that law. By multilinearity of $W_v$ and $W_v g$, the density integrates to one at each environment and the output obeys (2) with first marginal $\pi$. No sampling of random measures is required.

For integers $s\ge2,t\ge0$ write $m_{s,t}=E[P^s X^t]$, $q_{s,t}=m_{s,t}(\mathscr T\gamma)$, and for $\gamma'$ write $m'_{s,t}$ similarly. With $\mathcal B(x,y)=(x-y)^2(x+2y)$,
$$
 \begin{split}
 \Phi(\gamma')-\Phi(\gamma)&=\frac{2\lambda}3\sum_{s\ge2,t\ge0}
 \frac{\mathcal B(q_{s,t},m_{s,t})-\mathcal B(q_{s,t},m'_{s,t})}{s(s-1)}
       +R,\\
 0\le R&\le\lambda^2\sum_{s\ge2,t\ge0}
                   \frac{((m'_{s,t})^2-m_{s,t}^2)^2}{s(s-1)}.       \tag{5}
 \end{split}
$$
In particular $\mathscr T$ strictly increases $\Phi$ unless $\mathscr T\gamma=\gamma$. A maximizing channel exists and every maximizer is stationary.

**Proof.** Realize $\gamma,\gamma'$ as two-level hard input laws with inverse parameters $1,\theta=e^{-\epsilon}$. At the outer root take the conditional law of $P$ given $X$; every $P$ denotes the Bernoulli law of the terminal state. By (1) the difference of the two scores divided by $\epsilon$ tends to the left side of (5). Apply [South XIV (10)–(11)](../planting/HIERARCHICAL-MELLIN.md) before taking that limit. The hard-forest test with $k$ outer blocks of sizes $b_1,\ldots,b_k$ has mass $1/(k\theta)$ times the product law with probabilities
$$
 \Pr(b_i=b)=\theta\prod_{j=1}^{b-1}(j-\theta)/b!,\quad b\ge1.
$$
On the all-singleton test both input features are $E X^k$. Otherwise the feature is $E\prod_i E[P^{b_i}\mid X]$. A single nonsingleton of size $s$ with $t=k-1$ singletons reads $m_{s,t}$. For every fixed $k$ the total mass with two or more nonsingletons is $O_k(\epsilon^2)$, and after dividing by $\epsilon$ the mass for a single size-$s$ nonsingleton (any position) tends to $1/[s(s-1)]$. The latter convergence also holds in total mass over $s$ since the limiting weights sum to one and $1-\theta\sim\epsilon$.

The tilted outgoing feature on this shape tends to $q_{s,t}$: its child law uses tilt $W_v(P)^\theta/E[W_v(P)^\theta\mid X,\text{lists}]$, converging to that in (4), and its singleton average given the full initial environment tends to $g(X)$. All these features are bounded by one. The absolute Bregman difference and square of the difference of warning features are bounded by a constant times $E X^k$ (each input block moment is at most $X$). The nonsingleton mass at size $k$ divided by $\epsilon$ is at most $(1-\theta^k)/(k\theta\epsilon)\le1/\theta$. Now $\sum_{k\ge1}E X^k<\infty$, justifying passage to the limit, including the bound on $R$.

Take $\gamma'=\mathscr T\gamma$. Equality of the whole array of moments forces equality of the joint laws: moments with $s=0,1$ are already fixed and polynomials determine probabilities on the square. For existence, the martingale laws of prescribed first marginal form a compact weakly closed set. For each arity the entropy integrals are continuous there: the denominator is positive almost surely, the negative part of $r\log r$ is bounded, and on the set $-\log z>K$ the conditional positive-part integral is at most $-\log z$ since $0\le W\le1$. This gives the uniform tail bound also for random list sizes. Consequently a maximum is attained. The map (4) is weakly continuous by the same truncation, since $W_v(P)$ vanishes on its zero set. The bounded ascent plus (5) implies all subsequential limits of iterates are stationary; this does not assert convergence to a unique or global maximizer.

## 4. Two additional restrictions on the posterior recursion

The recursion is monotone for conditional convex order. Indeed, assume an input report $P$ comes from a finer report $\widetilde P$ with $E[\widetilde P\mid X,P]=P$. Draw these extensions independently and tilt by $W_v(\widetilde P)/W_v(X)$. Conditional on all the coarser reports and the environment, the finer output has conditional mean $g(P)$ by multilinearity of $W_v g$ and $W_v$; the coarse marginal is tilted by $W_v(P)/W_v(X)$. This gives the martingale coupling at output. In the scalar case the two fixed endpoints $P=X$ and $P\in\{0,1\}$ are the bottom and top of this order. Order preservation alone does not compare the scores.

The hard atom at one evolves without the soft interior. Put $a(x)=\Pr(P=1\mid X=x)/x$ when $x>0$ and set it to zero at zero. Then for $X'=g(X)>0$,
$$
 a_{\rm new}(X')=
 E\left[\left.
     \frac{1-\prod_{+}(1-X_iX_j a(X_i)a(X_j))}
          {1-\prod_{+}(1-X_iX_j)}
                         \right|X'\right].                        \tag{6}
$$
Here the conditional expectation is in the original environment. Indeed $g(P)=1$ on live states exactly when $A(P)=0$ and $B(P)>0$; its numerator under the tilt is the probability of some forced positive pair times $B(X)$. Divide by $W_v(X)$ and by the prior $X'$. Conditional independence of the arms is used **before** the tilt. Formula (6) gives a scalar functional equation that any winning stationary channel must satisfy. It does not classify all solutions.

## 5. Applicability

The initial uniform estimate is valid for arbitrary bounded compatibilities and independently queried terminal states. The stationary ascent uses the particular positive remainder in South XIV. For a critical scalar trial a positive value of $\Phi$ constructs a strict improvement at some narrow spread. If the best value is zero, first-order improvements are ruled out uniformly, but second-order terms, widely separated scales and other scalar marginals remain. This note does not improve the certified 3-SAT lower bound.

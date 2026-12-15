# The upper side by comparing survival probabilities

This is an alternative derivation of the **upper bound of [Ayre, Coja-Oghlan and Greenhill, Theorem 1.3](https://arxiv.org/pdf/1812.09691#page=3)**. It uses their variational criterion. The comparison below works directly with hard constraints. It does not count solutions with positive temperature weights. The lower side needs a different argument.

## A finite comparison

Work with $n$ vertices and $k$ colours. A unary mark with parameter $u$ does nothing with probability $u$ and otherwise forbids a uniform colour at its vertex. All such draws are independent. Condition on the locations and parameters of the marks and the ordinary edges. Write $W$ for the probability, over the private draws only, that at least one colouring survives.

Fix $\alpha=2^{-m}$, $m$ a nonnegative integer. Compare two types of update to this environment.

* **Pair update.** Toss a fair coin. On heads add an ordinary edge between two independent uniform vertices, allowing loops. On tails multiply $W$ by $q(u,v)$ for two independent samples of a test law $P$. Scalar multipliers accumulate separately.
* **Single update.** Add a unary mark at a uniform vertex with parameter sampled from $P$.

For every fixed environment the expected new $W^\alpha$ under the pair update is at most that under the single update. If $W=0$ both sides vanish. Otherwise condition on survival. In each outcome let $X_i$ be the unit vector of the forced colour if every surviving colouring agrees at vertex $i$, and zero if two surviving colourings differ there. For a test parameter set $X_u=(1-u)\mathbf1/k$. Define the Gram kernel
$$
 A_{ab}=\mathbb E[\langle X_a,X_b\rangle\mid\text{survival}].
$$
All entries are in $[0,1]$. Adding edge $ij$ has survival ratio at most $1-A_{ij}$, since a coincident forced colour kills every solution. Adding a unary mark has ratio exactly $1-A_{iu}$, and the scalar is $1-A_{uv}$.

For a finite set of indices the matrix with entries $1-(1-A_{ab})^\alpha$ is positive semidefinite. Indeed, iterate $H\mapsto(A+H\circ H)/2$ from zero, with entrywise products. Each iterate is positive semidefinite by the Schur product theorem, and each entry increases to $1-\sqrt{1-A_{ab}}$, including at $A_{ab}=1$. Repeat this square-root transformation $m$ times. Evaluating the resulting quadratic form on the difference of the uniform vertex law and $P$ gives precisely the claimed inequality. Finite test laws suffice by weak continuity of $\Phi$ and approximation on the unit interval.

## Poissonization

For a fixed total number of updates replace them one at a time. The other updates may be exposed first, since constraints intersect and the independent private draws commute in law. Next take a Poisson number of updates with mean $dn$. Write $G'$ for the multigraph with Poisson mean $dn/2$ independent ordered edges. Poisson splitting separates the scalar multipliers from the graph on the left, and separates the vertices on the right. With $D$ Poisson of mean $d$, and all parameters sampled independently from $P$, the resulting inequality is
$$
 \Pr(G'\text{ is colourable}) \,
 \exp\!\left(\tfrac{dn}{2}(\mathbb E q(U,V)^\alpha-1)\right)
 \le \left(\mathbb E Z(U_1,\ldots,U_D)^\alpha\right)^n .
$$
With only ordinary edges the survival probability is an indicator, so taking a fractional power leaves it unchanged. With only unary marks it is a product of one-vertex survival probabilities.

Upon taking logarithms, the exponent per vertex on the resulting upper bound is
$$
 R(\alpha)=\log\mathbb E Z^\alpha-\tfrac d2(\mathbb E q^\alpha-1).
$$
At zero $R(0)=0$ and $R'(0+)=\Phi_d(P)$. Indeed $|\log Z|\le D|\log(1-1/k)|$ and $|\log q|\le|\log(1-1/k)|$, which dominate the respective right difference quotients. If the test is negative, fix a sufficiently small dyadic $\alpha$ before sending $n$ to infinity.

The probability of no loops is $e^{-d/2}$. Independently, distinct unordered pairs appear with probability $1-e^{-d/n}\le d/n$. Removing the loop factor and using monotonicity thus gives an exponentially small upper bound for colourability in the ordinary binomial graph. For a density above the infimum, use any smaller positive density with a negative test and the same monotonicity.

## A quantitative shortcut for the sign

The formal proof avoids differentiating the fractional moment at zero. For $0<x\le1$ and $\alpha\ge0$, use $e^{-t}\le(1+t)^{-1}\le1-t+t^2$ with $t=-\alpha\log x$. This gives
$$
 1+\alpha\log x\le x^\alpha\le1+\alpha\log x+\alpha^2\log^2 x.
$$
Write $M=\mathbb E Z^\alpha$, $C=\mathbb E q^\alpha$. Since $M\le e^{M-1}$, a sufficient exponent for the binomial graph, apart from its loop factor, is
$$
 M-1-\frac d2(C-1)
 \le \alpha\Phi_d(P)+\alpha^2d(d+1)\log^2(1-1/k).
$$
Every negative test therefore works with a sufficiently small **fixed** dyadic power. For a law without finite support, approximate the identity on the unit interval by measurable functions of finite range and push the law forward. Bounded convergence gives weak convergence. Continuity of the variational functional preserves strict negativity for some finite approximation.

For $k\ge2$ the hard law is a negative test at some large enough density. Thus at any $d$ strictly above the variational infimum we can first choose a smaller positive density with a negative test. Monotonicity yields a constant $c>0$ with
$$
 \Pr(G(n,d/n)\text{ is }k\text{-colourable})\le e^{d/2} e^{-cn}
$$
for every positive $n$, with the edge probability clipped at one. This proof does not need large-$k$ classification to establish the upper implication.

## Lean coverage

[Schur](../../../lean/lean-4.34.1/Response/ER/Schur.lean) and [Gram](../../../lean/lean-4.34.1/Response/ER/Gram.lean) verify the entrywise iteration through its boundary and the signed quadratic-form comparison. [Forced](../../../lean/lean-4.34.1/Response/ER/Forced.lean) checks the effects of constraints on the full set of surviving colourings. [Feature](../../../lean/lean-4.34.1/Response/ER/Feature.lean) constructs the corresponding Gram matrix. [Compare](../../../lean/lean-4.34.1/Response/ER/Compare.lean) proves the finite comparison for arbitrary weighted finite ensembles, including zero survival. [Ensemble](../../../lean/lean-4.34.1/Response/ER/Ensemble.lean) proves commutation for independent constraints, and [many_slots](../../../lean/lean-4.34.1/Response/ER/Operator.lean) compares an arbitrary finite number of updates. [Flow](../../../lean/lean-4.34.1/Response/ER/Flow.lean) and [Split](../../../lean/lean-4.34.1/Response/ER/Split.lean) handle Poisson splitting via commuting bounded operators. [The Poisson comparison](../../../lean/lean-4.34.1/Response/ER/Slots.lean) evaluates the independent scalar contribution. [Coins](../../../lean/lean-4.34.1/Response/ER/Coins.lean) proves monotonicity for the actual binomial experiment. [Simple](../../../lean/lean-4.34.1/Response/ER/Simple.lean) reduces Poisson repetitions to one Bernoulli trial per pair, and [Diag](../../../lean/lean-4.34.1/Response/ER/Diag.lean) handles the loop factor and the two orders of each edge. [Free](../../../lean/lean-4.34.1/Response/ER/Free.lean) verifies the effect of a private mark even after conditioning on a family of admissible lists. [Words](../../../lean/lean-4.34.1/Response/ER/Words.lean) and [Sites](../../../lean/lean-4.34.1/Response/ER/Sites.lean) prove the resulting product formula. The theorem `survival_bound` is a finite-$n$ inequality for the actual binomial colourability probability and every finite test law.

[Atomic](../../../lean/lean-4.34.1/Response/ER/Atomic.lean) identifies the integrals for finite laws. [Quadratic](../../../lean/lean-4.34.1/Response/ER/Quadratic.lean) bounds the moment error and [Decay](../../../lean/lean-4.34.1/Response/ER/Decay.lean) derives exponential decay. [Discretize](../../../lean/lean-4.34.1/Response/ER/Discretize.lean) allows arbitrary negative test laws. [Upper](../../../lean/lean-4.34.1/Response/ER/Upper.lean) proves `above_exponential` and `above_threshold` for the original binomial experiment. The ACG theorem is not an assumed axiom.

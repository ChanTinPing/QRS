# Locating the zero without differentiating a minimizer

Use $L=(2k-1)\log k-2$, $U=L+2$ and the same large-colour assumptions as in [the global minimum lemma](GLOBAL-MINIMUM.md). Write $E(P,Q)$ for the integral of the negative logarithm of the edge term and $T_d$ for the star update. Define

$$S(d)=\min_{\int u\,dP\le 2/(k-1)}\Phi_d(P).$$

The constraint set is fixed and compact. The Poisson series converges uniformly on compact density intervals, by comparison with a constant times the first moment at the right endpoint. This gives joint continuity and hence continuity of $S$.

## A derivative at a fixed law

Put $L_j$ equal to the expected log vertex term with $j$ inputs. Differentiating the exponential generating function shifts $L_j$ to $L_{j+1}$. The derivative series on a bounded density interval is dominated by a constant times $(j+1)b^j/j!$ for a fixed upper bound $b$. The one-letter identity evaluates the difference $L_{j+1}-L_j$. Consequently

$$\partial_d\Phi_d(P)=\tfrac12 E(P,P)-E(T_dP,P).$$

In the restricted set both means are at most $1/4$ by invariance. The linear term of the energy series alone gives $E(T_dP,P)\ge9/(16k)$, while $E(P,P)\le 1/(k-1)$. Thus every test decreases strictly. Testing a later minimum at an earlier minimizing law proves strict decrease of $S$.

## Why an earlier negative value is impossible

Suppose all tests are nonnegative at $b$ and some $\Phi_a(P)<0$ for $0<a<b$. Minimize $\Phi_x(Q)-\varepsilon x$ on $[a,b]$ times all laws with $\varepsilon=-\Phi_a(P)/(2b)$. Comparison with $(a,P)$ excludes the right endpoint. At the minimizing pair the law is a fixed point by [first variation](FIRST-VARIATION.md). The derivative with respect to density is therefore $-E(Q,Q)/2-\varepsilon<0$, contradicting minimality even at the left endpoint.

This argument needs no differentiability or continuous choice of the optimizer. On $[L,U]$ the global minimum lemma equates the existence of a negative test to $S(d)<0$. The two endpoint signs then identify the unique zero with the infimum over all positive densities.

The formal steps are [density_derivative](../../../lean/lean-4.34.1/Response/ER/Density.lean), [no_earlier_negative](../../../lean/lean-4.34.1/Response/ER/Early.lean) and [locate](../../../lean/lean-4.34.1/Response/ER/Monotone.lean). The last theorem takes both endpoint signs as hypotheses.

## Both endpoint signs

For given inputs let $v=k\Pr(\text{colour 1 missing})$ and $w=k^2\Pr(\text{colours 1 and 2 missing})$. We have $w\le v^2$. The first two Bonferroni terms give $v-Z\le w/2$, while the second moment gives $v/Z\le1+v$. Therefore
$$
 0\le\log v-\log Z\le(v-Z)/Z\le(w/v+w)/2\le(v+w)/2.
$$
The second term uses the probability of a particular *pair* being absent. This is useful because Poisson averaging gives $\mathbb E w=(\mathbb E v)^2$ exactly. With $m=\int u\,dP$, put $a=k\exp(-d(1-m)/k)$. The expected log of $v$ equals $\log k-dE(P,\delta_0)$. Completing the square in the positive kernel yields
$$
 \Phi_d(P)\ge B(d)-(a+a^2)/2,\qquad B(d)=\log k+\tfrac d2\log(1-1/k).
$$
On the other hand $\Phi_d(\delta_0)\le B(d)$ by $Z\le v$.

At $L$ the small-mean restriction gives $a\le3/(2k)$ and $(a+a^2)/2\le 4/(5k)$. The odd series for $\log(1+r)-\log(1-r)$ at $r=1/(2k-1)$ lies strictly above $2r$ and at most $2r/(1-r^2)$. Substitution gives $B(L)>4/(5k)$ and $B(U)<0$. Thus $S(L)>0>S(U)$.

[Sharp](../../../lean/lean-4.34.1/Response/ER/Sharp.lean) proves the pointwise inequality, [Integrated](../../../lean/lean-4.34.1/Response/ER/Integrated.lean) its expectation, and [Scalar](../../../lean/lean-4.34.1/Response/ER/Scalar.lean) the numerical inequalities. [The theorem `variational_zero`](../../../lean/lean-4.34.1/Response/ER/Endpoints.lean) proves the zero characterization for $k\ge10000$ and $\log k\ge128$. This is a statement about the variational problem. Passing from the sign to random graph probabilities requires separate arguments.

## Matching the iterative definition in the paper

The same two-colour term controls the message itself. Since $\Pr(M\ge2)\le w/2$, we have $\beta\le w/(2Z)\le(v+w)/2$. The restriction $m\le2/(k-1)$ therefore implies an output mean at most $4/(5k)\le 1/(k-1)$ throughout the window. In particular the restricted minimizer meets the sharper bound used in (3).

Starting the update at any law in the restricted set gives a gap at most $2c^n$ against the fixed law on unit Lipschitz tests, with $c<1$ from [the small branch estimate](SMALL-BRANCH.md). Every weak cluster point agrees on these tests and therefore on every moment. Compactness gives convergence, including from $\delta_0$. See [Iteration](../../../lean/lean-4.34.1/Response/ER/Iteration.lean) and [the full branch theorem](../../../lean/lean-4.34.1/Response/ER/Branch.lean).

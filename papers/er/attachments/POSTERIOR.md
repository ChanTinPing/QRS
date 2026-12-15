# From counted pairs to the graph posterior

The posterior approach to [the colouring recursion](CHANNEL.md) only needs channel tests that can arise in the graph experiment. This note isolates two finite steps in making that distinction. The counting estimate and the passage through random holes are separate tasks.

## Removing unlikely pairs after observing the graph

Let $p(g,w)$ be a joint law on the observation and the planted record. Put $m(g)=\sum_w p(g,w)$ and use any comparison law $q(g)$. Include public pins and any public types in the observation. Given $g$, draw two independent posterior records. Let $B_g$ be a set of ordered record pairs. Only on those pairs suppose
$$
 p(g,x),p(g,y)\le c\,q(g).
$$
Then the posterior sampling probability satisfies
$$
 \Pr((x,y)\in B_g)^2 \le c^2 \sum_g q(g)|B_g|.                 \tag{1}
$$

Indeed its contribution $b_g$ equals $\sum_{B_g}p(g,x)p(g,y)/m(g)$, taken as zero when the marginal vanishes. It is at most $m(g)$, while $m(g)b_g\le c^2 q(g)^2|B_g|$. Multiply and use Cauchy–Schwarz with weights $q(g)$. This never divides by a proposed lower bound for a typical number of solutions. [Lean](../../../lean/lean-4.34.1/Response/ER/Posterior.lean) proves the estimate including zero-marginal observations.

In particular, if each typical marked record costs at most $\exp(-nS+o(n))$ relative to the ordinary graph, and the expected number of mixed typical pairs is at most $\exp(n(2S-\delta)+o(n))$, the probability of a mixed typical posterior pair is exponentially small. Atypical records cost at most twice their one-copy probability, by posterior resampling. Revealing $o(n)$ additional bits costs at most $\exp(o(n))$ in the likelihood bound when the comparison law supplies fair bits. This implication still requires the hypotheses for the **same** observation model. In particular, using the mixed estimate for complete pairings in a model with sublinear unmatched sockets needs a completion or a direct count.

## Random binary observations

On a finite record law let $f_i(w)\in[0,1]$ be tests, with index law $\mu$. Choose an index $i$ independently and report a Bernoulli bit of conditional mean $f_i(w)$. Let $p$ be the current posterior on records and $\hat p$ its update. Define
$$
 A(p)=E_j (E_p f_j)^2,\qquad
 C(p)=E_{i,j}\operatorname{Cov}_p(f_i,f_j)^2
$$
with independent indices. Then $E[A(\hat p)\mid p]-A(p)\ge C(p)$. Indeed the posterior mean of $f_j$ has the same expectation as before the query. Its displacement on a yes answer multiplied by the yes probability is the covariance. Squaring costs at most the variance of the updated mean, even for deterministic answers. This gives
$\sum_{r<T}E C(p_r)\le1$ at every horizon. See [the Bayes update](../../../lean/lean-4.34.1/Response/ER/Pinning.lean) and [the budget](../../../lean/lean-4.34.1/Response/ER/PinBudget.lean).

## Why the two ends are the relevant tests

For a vertex sampled from $\mu$, let $x_i,y_i$ be two hard-colour indicators. On two posterior replicas $v,w$ form $M=E_i x_i(v)y_i(w)$. Its posterior mean is $m=E_i E_p x_i E_p y_i$. For every $t>0$,
$$
 2t E[(M-m)^2\mid p]\le 2t^2+C_x(p)+C_y(p).                 \tag{2}
$$
Expand the second moment on two independent indices. In each summand replace one replica's pair expectation at a time by the product of its means. Both remaining factors are in $[0,1]$. Apply $2t|z|\le t^2+z^2$ to each covariance. See [the two-replica identities](../../../lean/lean-4.34.1/Response/ER/Replica.lean) and [variance bound](../../../lean/lean-4.34.1/Response/ER/ReplicaVariance.lean).

When the pins use a uniform colour as well as a random vertex, the cost for one specified colour is at most $k^2$ times the full cost, by retaining the terms where both colours equal that one. At a uniform prefix length below $T$ the expected variance of each entry is therefore at most $2k/\sqrt T$ by (2). For fixed $k$ this gives simultaneous concentration of the whole two-replica table around its **conditional** mean. One may intersperse other independent choices of observation, since conditional mean squares increase in expectation.

For distinct colours, let $u_i,v_i$ be their one-replica probabilities. The disjointness of the two labels gives $4u_i v_i\le (u_i+v_i)^2\le u_i+v_i$. If the mean mass of every colour is at most $1/k+o(1)$, every off-diagonal entry of the conditional mean table is at most $1/(2k)+o(1)$. Consequently a typical table with a near-unit match in every row after scaling by $k$ must match the **diagonal**. There is no permutation left to identify. [Dichotomy](../../../lean/lean-4.34.1/Response/ER/CrossPin.lean) gives the finite version with explicit slack.

Thus exclusion of mixed posterior pairs would localize the diagonal second moments of the actual **vertex** reports to one of two regimes. To use [the two contractions](CHANNEL.md), one still needs to identify these moments with the update at an open socket, including the correct size bias and [removal of reverse information](REVERSE.md). Conditioning on a locally tree-like graph alone does not justify the identification.

[The observation bound](../../shared/observation.md) retains the two-replica table as a constraint on empirical channels. Its two-vertex deletion argument gives an alternative to introducing extra vertex pins.

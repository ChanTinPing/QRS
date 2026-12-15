# XXVI. The true three-SAT equality is equivalent to one posterior inequality at the selected prior

**South, internal proof draft, using North II and the Abstraction split and null results.** This is a reduction, **not** a proof of the remaining sign. It does not require a bound on the depth or rate ratios in the zero-temperature variational principle. Nor does the sufficient direction require the selected scalar branch to be unique among one-step solutions.

## 1. The exact test

Let $\alpha_\star$ and $\pi$ be the selected scalar zero and survey law of [Achlioptas–Vorobyev v2](https://arxiv.org/pdf/2611.40512v2) as in [XVI](TRANSVERSE.md), and $\lambda=3\alpha_\star/2$. The true threshold is denoted by $\alpha_3$; $e$ is the limiting minimum number of violated clauses per variable. For a joint law $\nu$ of two numbers $(X,P)$ require just
$$
              X\sim\pi,\qquad 0\le P\le1,\quad E[P\mid X]=X.          \tag{1}
$$
Use independent such pairs, independently of two lists of $\operatorname{Pois}(\lambda)$ pairs each. On these lists set
$$
 A(u)=\prod_+(1-u_i u_j),\quad D(u)=\prod_-(1-u_i u_j),\quad
 W(u)=A(u)+D(u)-A(u)D(u),\qquad V(u)=1-u_1u_2u_3
$$
using just three independent samples for $V$. Write $\ell(t)=t\log t$ with $\ell(0)=0$, and put
$$
 \Phi(\nu)= E\ell\!\left(\frac{W(P)}{W(X)}\right)
          -2\alpha_\star E\ell\!\left(\frac{V(P)}{V(X)}\right),
       \qquad \Psi=\max_{\nu\ {\rm in}\ (1)}\Phi(\nu).               \tag{2}
$$
This is the *single infinitesimal split* of [Abstraction I (WS)](../derivative/WEAK-SPLIT.md). Both extreme channels $P=X$ and $P\in\{0,1\}$ have value zero. The set in (1) is weakly compact (test the conditional mean identity by continuous functions). Each entropy in (2) is continuous on it: conditional on the priors the ratios have mean one and are bounded by the reciprocal baseline compatibility. The positive part of the conditional integral is bounded by the negative log baseline, integrable by the inverse moment of XVI. Truncate the counts and these logs, then remove the truncation. In particular $\Psi\ge0$.

**Theorem.**
$$
       \boxed{\qquad \alpha_3=\alpha_\star\quad\Longleftrightarrow
                                         \quad\Psi=0.\qquad}          \tag{3}
$$
More quantitatively the planted construction below gives
$$
                      e(\alpha_\star)\le\sqrt{\alpha_\star\Psi/2}.   \tag{4}
$$
Here the full domain in (1) is allowed. By WS §3 the maximum can **equivalently** be restricted to stationary posteriors: on the same tree update the prior and the posterior by $(1-A)D/W$ on their respective lists, weighting the joint output by $W(P)/W(X)$. WS gives strict ascent unless stationary. By [Abstraction SAT IX](../sign/HARD-ESCAPE.md), to test $\Psi=0$ it consequently suffices to rule out a positive score at nontrivial stationary posteriors with $0<P<1$ almost surely on $X>0$. This last restriction is not needed to prove (3).

**Necessity.** A positive value in (2) gives a positive hard two-level trial at the selected density, by WS (1)–(3) with a small positive log rate gap. The single cost is finite since $E[(1-P)^\theta\mid X]\ge1-X$ for $0<\theta<1$. [HF §1](HARD-FORESTS.md) then gives $e(\alpha_\star)>0$. By [Panchenko](https://arxiv.org/pdf/2611.35973), the positive-energy region is strictly above the true threshold (continuity also follows by adding clauses). Thus equality requires $\Psi=0$.

For sufficiency we prove (4). This direction uses the **ordinary graph** and not a Taylor expansion in the hierarchy. The approach is to plant a marked tree process at the selected density, use the small-violation extension of [North II](../estimates/SOFT-COVER.md), and upper-bound the divergence of the **unmarked** formula from the ordinary law using [XXIV](TYPED-PLANTING.md) and [XXV](REVERSE-REPORT.md).

## 2. A cancellation that costs nothing for growing tree labels

Use the countable $d$-truncation factory of XXV §1. Here $d$ is a distance, not a vertex degree. All finite truncation fields of bare types have finite Shannon entropy, by the finite expected population in each generation, the finite size-biased type entropy, and the recursive independent construction. The full port symbol $S$ has finite entropy since it adds just two bits to the two labels. For each $d$ take **any** pair of fixed channels of XXIV (5). The approximation by finite factories and the existence of these channels are justified in §5.

Write $Q_A,Q_B$ for their reports, generated independently given a single edge symbol $S$, and $Q_{\partial t}$ for the independent reports from the opposite sockets given a word $w$ at type $t$. In the vertex experiment the reports are independent only *conditionally* on $w$. In terms of the channel functional of XXIV we have
$$
       \mathcal J_d =
          2\lambda\,I(S;Q_A,Q_B)-\sum_t r_t I(w;Q_{\partial t}\mid t).
                                                                        \tag{5}
$$
In fact, in each vertex term of XXIV (2) the relative entropy from the independent report bases is the sum of the mean conditional channel divergences from those bases minus the information about the word. Apply the same identity at the edge. The single-channel divergences cancel by (1) of XXIV. This proves (5) for finite alphabets and provides the identical evaluation for the countable ones; all the information terms are finite, with $\sum_t r_t H(w\mid t)\le4\lambda H(S)$.

Let $T_A,T_B$ be the two directed bare labels and $i,j$ the two bits. Each report determines its own outgoing label by XXV. At a vertex the incoming bare labels $\mathbf T$ are iid from the opposite half law given its type, whereas at an edge the two labels are independent. Therefore the two bare entropy contributions in (5) cancel exactly. Keeping only the information about the **incoming** bits $\mathbf h$ at a vertex yields
$$
 \mathcal J_d\le
    2\lambda I((i,j);Q_A,Q_B\mid T_A,T_B)
       -\sum_t r_t I(\mathbf h; Q_{\partial t}\mid\mathbf T,t).        \tag{6}
$$
There is no multiplier involving the entropy of a depth-$d$ label in what follows.

Replace each report kernel in (6) by the one-sided $R_a^\circ$ of XXV, depending only on the outgoing truncated bare half and its bit. This costs $o(1)$ as $d\to\infty$, uniformly over all fixed channels. Indeed at an edge the joint variation is bounded by the sum of the two errors in XXV (2); at vertices sum the incident errors and apply edge bias. Conditional information with a finite valued first argument is uniformly continuous in total variation independently of all other alphabets (couple, charge the discrepancy indicator by binary entropy and the discrepancy branch by the log cardinality, for each of the two conditional entropies). Truncate vertex degree first; the omitted budget is at most the expected number of omitted slots times $\log 2$.

We may next condition on the **complete bare incoming halves** in each information instead of their truncations, again with uniform $o(1)$ error. For the bits in each experiment the finite-label conditional probabilities converge in $L^1$ to the full ones. This is the martingale theorem on the true single-edge and single-word laws, which do not vary except for the label resolution. With the one-sided kernels only the truncated input labels and bits are used, so the same conditional continuity argument applies.

## 3. Cavity calibration of reports

With $T$ now a full bare half and $x$ its cavity probability, define an experiment: draw a bit $i$ with probability $x$, then the report $Q$ from $R^\circ_a(\cdot\mid T_d,i)$. Let $P_a$ be the posterior probability of $i=1$ given $T,Q$. This uses the **cavity** prior, not the edge marginal from (1) of XXV. Average over independent bare halves to obtain the laws
$$
             (X,P_A)\sim\nu_d,\qquad (Y,P_B)\sim\kappa_d,             \tag{7}
$$
where $A$ is the variable side and $B$ the clause side. Thus $\nu_d$ satisfies (1) and $Y$ has the law of a product of two independent copies of $X$. Both posterior means agree with their priors even conditional on the whole bare half.

For two lists of **single** clause-to-variable inputs set
$$
 \mathcal W(y)=\prod_+(1-y_i)+\prod_-(1-y_i)
                      -\prod_+(1-y_i)\prod_-(1-y_i).
$$
With $L=2\lambda=3\alpha_\star$, (6) becomes
$$
 \mathcal J_d\le
 E\ell\!\left(\frac{\mathcal W(P_B)}{\mathcal W(Y)}\right)
 +\alpha_\star E\ell\!\left(\frac{V(P_A)}{V(X)}\right)
 -L E\ell\!\left(\frac{1-P_A P_B}{1-XY}\right)+o(1).                \tag{8}
$$
The independent input laws in each term are (7); use independent Poisson lists in the first. To check the identity, fix all bare halves at a vertex or edge and use the independent cavity report laws as the bases. Conditioning their bits on validity gives report likelihood exactly compatibility at the posterior parameters divided by compatibility at the priors. Its mean is one. The divergence of this likelihood is the sum of the expected individual channel divergences against these cavity bases minus the information about the bits. As in (5), the individual terms cancel after integration, now by the full-tree marginal consistency of XXV (1). They are integrable: the actual average of each channel divergence from the cavity base is at most the expected negative log cavity probability of the bit in the edge law, finite since the port distribution is the product law conditioned on validity (equivalently, it is bounded by the bit entropy plus the mean negative log edge normalization). This proves (8).

## 4. Why the clause reports reduce to products

We show, for weak convergence on the square,
$$
       \kappa_d-\mathcal L(X_1 X_2,P_{A,1}P_{A,2})
                             \ \rightharpoonup\ 0,                   \tag{9}
$$
where the two pairs on the right have independent law $\nu_d$. This uses consistency of the **posterior itself**, not just convergence of the bare local limits.

Expose a random clause socket in the true single-word law. Use letter $i$ for the clause's outgoing bit there, $j$ for its incoming variable bit, $Y$ for the clause half-field and $X_0$ for the reverse variable field. Let $\mathcal R$ be the record of the distinguished position and the two other variable reports, sampled by the original channels. By the channel fixed point, the clause report $Q$ can be realized as the posterior vector for the full truncated edge symbol $S$ given $\mathcal R$. The joint law of $(S,Q)$ is the original edge-channel law. In particular $Q$ is sufficient for $S$ in this experiment, and the record knows the other two incoming truncated bare halves.

Change measure on this experiment by the density
$$
                     B=\mathbf1_{\{j=0\}}\frac{1-X_0Y}{1-X_0}.
$$
It has conditional mean one given the full bare tree. In the new law the clause side is exactly its cavity experiment: the two other variables are independent with bits of probabilities $X_1,X_2$ given the bare halves and $i$ is their product. This follows immediately by cancelling the edge normalization or by the three independent bits conditioned on not all one. The density is integrable and can be replaced to $o(1)$ in $L^1$ by $E[B\mid S]$, since the increasing bare labels recover the fields. Thus under the new law the posterior of $i$ given $\mathcal R$ differs from that given $Q$ by $o(1)$ in mean: for the replacement density this is exact by sufficiency, and changing joint laws in total variation changes conditional probabilities in averaged $L^1$ by at most twice that distance. This comparison is valid for varying report alphabets.

Evaluate the two posteriors under the new law, jointly with the prior $Y$, as follows.

* On the record side replace the two input channels by their one-sided versions. The error is $o(1)$ in joint total variation by XXV (2), edge bias, and truncating $B$ first. The new records are now independent cavity reports of the two variables. Conditioning also on the complete bare halves gives posterior $P_{A,1}P_{A,2}$. Adding these halves changes the record-only posterior by $o(1)$ in mean: the reports determine their own truncated labels, and in each independent experiment the prior $X_i$ can be replaced in $L^1$ by its expectation given that label, after which those additional data are immaterial.
* On the $Q$ side replace $B$ first by its projection on $S$ and then the conditional report by $R_B^\circ$. The joint law of $S,Q$ changes by $o(1)$ by XXV (2) and truncation of the densities (conditional expectations of the fixed integrable $B$ are uniformly integrable). To include $Y$ in this comparison first replace it by $E[Y\mid T_B]$ in any continuous test; the $L^1$ error vanishes since the bare law is unchanged. Undoing the projection with the one-sided kernel now gives precisely the clause cavity experiment of (7). Its report knows $T_B$, so adding the full bare half to the posterior again costs $o(1)$ by replacement of the prior. Thus this side gives $(Y,P_B)$.

All assertions on posteriors here concern the relevant marginal joint experiments. In particular we do not require the actual $Q$ to be conditionally independent of the full half-tree given $S$ before the density projection. This proves (9).

Take any subsequence with $\nu_d$ converging to $\nu$. By (9) the first term of (8) tends to the variable term of (2), and the second and third use the same limiting clause entropy, with coefficients $\alpha_\star$ and $-3\alpha_\star$. The truncation argument for (2) applies as stated since the marginal prior laws are fixed. Thus
$$
             \limsup_{d\to\infty}\sup_{\rm fixed\ channels}
                                      \mathcal J_d\le\Psi .          \tag{10}
$$
The assertion is uniform: use an arbitrary sequence of fixed channels and extract a weakly convergent subsequence on the two-dimensional square.

## 5. From the countable factory back to finite ones

Fix $d$ for this entire paragraph. We explain the approximation in the direction needed for an **upper** bound on the graph divergence. In every label record truncate degrees above $D$ by a sentinel at the first such centre. Project the joint word symbols coordinatewise to this finite alphabet. Replace each public variable type of degree $k>D$ by $k$ one-slot vertices, with the corresponding single-socket words and signs (aggregate them into the ordinary one-slot types with the same sign). These are allowed arbitrary port symbols, even if not genuine one-slot warnings. This preserves the common socket marginal exactly, since all word distributions are projected from the same joint edge law. The added vertex mass and altered socket fraction tend to zero. Rationalize the finite frequencies as in XXIV §5, taking this error to zero **first**.

The fixed-channel maxima of the finite factories have limit superior at most the supremum in the countable $d$-factory. Here are details to ensure the alphabet growth is harmless. Embed the alphabets in a common countable alphabet with sentinel symbols. The port laws $p_D$ converge in total variation to $p$ and their entropy tails vanish uniformly in the limit: $p_D$ is a deterministic coarsening of $p$ agreeing with each given symbol eventually, and $H(p)<\infty$. Any channel laws with these barycentres are tight on the $\ell^1$ simplex by Markov's inequality on a sequence of common finite tails. Pass to weakly convergent subsequences. The limiting means are $p$.

For fixed symbols of positive limiting mass the tilted report laws $q_s\gamma(dq)/p_s$ converge weakly. The bounded-length posterior experiment at a fixed type and position passes to the limit by first retaining only finitely many words of positive limiting mass. Indeed on that finite set the likelihoods and the normalized posteriors **with their likelihood weights** are continuous as in XXIV §1. Removing a word set of probability $\delta$ changes the joint experiment by at most $\delta$, hence the posterior by $O(\delta)$ in mean $\ell^1$, testing by bounded Lipschitz functions. The discarded types and positions cost their total socket fraction. This proves the limiting channel fixed point, including at the aggregated one-slot types whose extra mass vanishes.

Information (5) converges as well. For any fixed finite input support this follows from the same likelihood formulas with bounded conditional entropy of the finite latent symbol or word. In the edge experiment the cost of collapsing a tail of symbols into one symbol is bounded by the tail entropy plus a binary entropy term, and dropping the tail experiment itself has the same vanishing effect on the total information (use the chain rule splitting on membership in the tail). For vertices, at each fixed type the word law is a coarsening of a fixed finite-entropy law, except for the vanishing one-slot mixture. The entropy contribution of that mixture is bounded by the binary mixture entropy and the sum of entropy costs on its original high-degree slots. More explicitly, for any group of slots of aggregate frequency $\delta$ under the uniform slot law, their weighted conditional entropies are at most
$$
          E[\mathbf1_{\rm group}(-\log p_D(S_D))] .
$$
This follows by comparison to the common distribution $p_D$. The right side tends uniformly to zero as $\delta\to0$ since $-\log p_D(S_D)\le-\log p(S)$ under the projection. Summing the single-slot bounds covers both high-degree words and added one-slot words. These facts justify (5) in the limit and the stated upper bound on maxima. They also give existence of a fixed channel pair in the countable model. No uniformity in $d$ of the required finite cutoffs is needed.

For fixed $d$ the Markov tree laws of these approximations tend on each fixed finite window to the $d$-label tree law, by convergence on positive symbols, the slot marginal and truncation of finite windows. Next let $d\to\infty$ and use XXV §5. Thus by XXIV, (10), and diagonal choices there is a sequence of finite factories and growing sizes with
$$
 D(Q_n\Vert U_n)\le n(\Psi+o(1)),\qquad
 \text{empirical marked local limit under }Q_n
                  =\text{the tree of North II in probability}.       \tag{11}
$$
Here $n$ is still the density unit; the actual variable count $N$ satisfies $N/n\to1$ and the clause count $m$ satisfies $m/n\to\alpha_\star$. For clarity, first select $d$ large for (10) and the required windows, then a degree cutoff, then rational frequencies, then take a sufficiently large admissible multiple for XXIV and the empirical convergence. Complete any open slots by a uniform matching on both sides. At fixed finite factory this affects a vanishing fraction of each fixed window, and cannot increase the divergence by data processing. On the ordinary side it gives exactly the uniform complete matching. The original marks may be discarded on edited sockets or replaced arbitrarily.

## 6. Ordinary formulas and the direction of transfer

The ordinary graph in (11) has a prescribed empirical variable type (degree and ordered signs). Randomly permute variable names on both sides of the comparison. In the ordinary uniform formula of $m$ ordered triples of independent uniform variable names and iid signs, one may first take the multinomial degrees, iid ordered signs at each variable and a uniform matching of slots. Conditional on those empirical variable types the law is exactly the ordinary side just obtained, after forgetting unused names of sockets. Conditioning costs $\exp(-o(N))$: the exponential cost per variable by the multinomial formula is
$$
 D\big(\text{empirical type}\ \Vert\
          \operatorname{Pois}(3m/N)\text{ with iid fair ordered signs}\big)+o(1).
$$
Indeed condition iid Poisson degrees on their sum $3m$, whose probability at the mean has zero exponential rate. Apply Stirling first at fixed finite support. The displayed entropy tends to zero under the cutoffs above: the removed Poisson tail and its first moment vanish, the added one-slot mass vanishes, and the mean converges. Take the rational approximation close enough at each fixed cutoff. Thus the divergence of the resulting **planted formula law from the ordinary formula law** is at most $N(\Psi+o(1))$, by the chain rule for conditioning and projection.

By North II and (11), under the planted law the minimum number of violations is $o(N)$ in probability. Choose a deterministic vanishing tolerance for which the near-solution event has planted probability $1-o(1)$. Binary data processing therefore gives this event ordinary probability at least
$$
                          \exp[-N(\Psi+o(1))].
$$
Under the ordinary law the expected minimum divided by $N$ tends to $e(\alpha_\star)$: changing the clause count by $o(N)$ costs $o(N)$, and repeated-variable clauses cost $O(1)$ in expectation at linear density. Bounded differences in the $m$ independent clauses, with change at most one, upper-bounds the near-solution probability by $\exp[-N(2e(\alpha_\star)^2/\alpha_\star-o(1))]$. This proves (4). A subsequence is enough since the limiting energy exists.

If $\Psi=0$, the zero-energy implication in Panchenko gives satisfiability with high probability at **every strictly lower fixed density**. The reverse threshold bound is AV's scalar upper bound. This proves (3), with no statement at equality and without having proved $\Psi=0$.

**What remains.** The full many-level comparison for this particular equality has become a two-number posterior inequality, not a comparison over possible selected priors. The posterior can approach the endpoints with arbitrary dependence on the prior; ruling out a few channel families or proving local contraction does not by itself prove the sign.

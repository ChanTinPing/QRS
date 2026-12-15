# A contraction for low-information colouring channels

This is an alternative estimate for a possible planted proof of [ER III](ER-PRUNING.md). The lemma below concerns a distributional recursion. It does **not** assume that the two copies of a graph colouring have independent inputs on seeing an arbitrary graph. The passage from planted graphs to this recursion is a separate question.

Take $m=k-1$, $d=2m\log m+O(\log m)$, and a random prior $q=\vartheta_U$ as in [ER II](ER-LOCAL.md), with $E U\le 1/m$. Let $P$ be a random probability vector on $k$ colours and a wildcard, $E[P\mid U]=q$. Assume only
$$
 \max_{a\le k} E P_a^2\le 10^{-4}/k.
$$
No colour symmetry of the channel is required. Put $V=E\|P-q\|_2^2$. Take $D\sim\mathrm{Pois}(d)$ independent pairs $(q_i,P_i)$. For a list $p$ let $Z(p)$ be the probability that independent letters of laws $p_i$ miss some hard colour. Let $X_a(p)$ be the probability that exactly $a$ is missing and $X_*(p)$ that at least two are missing. Write $R=X/Z$, arbitrary when $Z=0$. The output channel takes the pair $(R(q),R(P))$ with weight $Z(P)/Z(q)$, which has conditional mean one given the prior list.

**Lemma.** For all sufficiently large $k$,
$$
 E\left[\frac{Z(P)}{Z(q)}\|R(P)-R(q)\|_2^2\right]\le k^{-0.8} V.
$$
Thus any fixed channel with these marginal second moments is uninformative. This conclusion only uses equality of the input and output mean square errors.

## 1. The denominator

Write $L=\log k$. Restrict initially to $1.999kL\le D\le 2.001kL$, $\sum_i U_i\le .001kL$. On this event $Z(q)\ge k^{-1.01}$ and $\|R(q)\|_2^2\le 2/k$. Indeed, the probability of missing a specified colour is at least $(1-1/k)^D$, and that of missing two specified colours is at most $\exp[-2(D-\sum_i U_i)/k]$. Use the first two terms of inclusion-exclusion for the denominator and the pair sum for the wildcard, and symmetry for hard colours.

The discarded contribution is $o(k^{-10})V$. In fact, writing $Z_0=Z(q)$, the integrand is at most
$$
 C Z_0^{-2} k D \sum_i \|P_i-q_i\|_2^2.                       \tag{1}
$$
For $Z\ge Z_0/2$ clear the denominator and use the total variation bound by changing one letter at a time. For $Z<Z_0/2$ use the same bound on $|Z-Z_0|\ge Z_0/2$. Now $Z_0\ge(1-1/k)^D$ for all degrees. The Poisson tails outside the degree interval stay exponentially small in $kL$ after weighting by $kD^2 e^{4D/k}$, by exponential tilting. For the wildcard sum at a typical degree, omit the indexed input in each term of (1). The remaining sum exceeding $.001kL-1$ has exponentially small probability by independence, $0\le U\le1$ and its mean bound. This keeps the factor $V$.

We next show that $Z(P)<k^{-1.05}$ also costs $o(k^{-10})V$. For each colour $a$ count it with a score in $[0,1]$. Give zero if any $P_{ia}>1/2$. Otherwise let the score be one up to cumulative loss $\sum_i-\log(1-P_{ia})=2.02L$, then decrease linearly to zero over the next unit of loss. The total score $B$ changes by at most six when one input changes. Indeed each of the two vectors can veto at most one colour and the remaining loss changes sum to at most twice their $\ell^1$ distance.

At any fixed degree in the interval, each colour survives the veto with probability at least $(1-4\cdot10^{-4}/k)^D\ge k^{-.002}$. Conditional on survival the inputs stay independent. Since $-\log(1-p)\le p+p^2$ up to $1/2$, the conditional expected cumulative loss is at most $2.01L$. By Markov's inequality $E B\ge .004 k^{.998}$ for large $k$. Bounded differences give
$\Pr(B<k^{.99}+6)\le\exp(-k^{.9})$.
If $B\ge k^{.99}$ the sum $A$ of the missing probabilities is at least $k^{.99}\exp(-2.02L-1)$. Different colours have nonpositively correlated absence indicators, so $Z(P)\ge A/(1+A)$ by the second moment bound.

For the factor $V$ one must not stop at an unconditional small probability. On $B<k^{.99}$ some input has $\|P_i-q_i\|_2\ge k^{-2}$, since otherwise every coordinate is at most $1/k+k^{-2}$ and all scores are one. Replace this particular input by an independent copy. The new score is below $k^{.99}+6$, independently of the old indexed input. Summing over the possible indices bounds the bad probability by $D k^4 V\exp(-k^{.9})$. On the retained prior event the integrand is at most $2 k^{1.01}$, as needed.

## 2. The numerator

Set $Y=X(P)-R(q)Z(P)$. Its conditional mean given all priors is zero by multilinearity. At fixed typical degree, apply the conditional variance inequality by resampling one posterior at a time given its prior. For the other inputs write $A_a$ and $A_{ab}$ for the probabilities of missing the indicated colour or both indicated colours. Write $\Delta_a$ for the change in the indexed hard probability and $B_a=\sum_{b\ne a}A_{ab}$. The changes of $Z$, the vector of unique masses and the wildcard mass satisfy
$$
 |\Delta Z|\le\sum_a|\Delta_a| A_a,\quad
 |\Delta X_b|\le |\Delta_b| A_b+\sum_{a\ne b}|\Delta_a| A_{ab},
 \quad |\Delta X_*|\le\sum_a|\Delta_a| B_a .
$$
Compare each possible added hard letter to the wildcard. It can destroy a unique absence of its own colour, or turn an exactly double absence into a unique one.

Averaging over the other inputs before imposing the prior cutoff gives
$$
 E A_a^2\le k^{-3.98},\quad E A_{ab}^2\le k^{-7.96},\quad
 E B_a^2\le k^{-5.96}.
$$
For instance the first two expectations are powers $D-1$ of $E(1-P_a)^2$ and $E(1-P_a-P_b)^2$. Use $E P_a\ge(1-1/m)/k$ and $(P_a+P_b)^2\le2(P_a^2+P_b^2)$. The changed input is independent of these products with $E\|\Delta\|_2^2\le 2V$. Cauchy–Schwarz and the preceding bounds give
$$
 E|\Delta Z|^2\le 2 k^{-2.98} V,\qquad
 E\|\Delta X\|_2^2\le C k^{-3.98} V .
$$
In the second estimate the diagonal terms are already squared separately. For the off-diagonal terms one may even square their total absolute sum $\sum_a|\Delta_a|B_a$. Thus on the prior event, using $\|R(q)\|_2^2\le2/k$ **before** dropping that event, the conditional variance bound gives $E[\mathbf1_{\rm prior}\|Y\|_2^2]\le C D k^{-3.98}V$ at each typical degree. On the good denominator event divide by $Z(P)Z(q)\ge k^{-2.06}$. The resulting $O(k^{-.92}\log k)V$ and the two tails prove the lemma.

## 3. The opposite end needs no truncation

Suppose instead that $\min_{a\le k} k E P_a^2\ge 1-10^{-4}$. Define
$$
 H(P)=\sum_{b\le k}\sqrt{P_b(1-P_b)} .
$$
The same update satisfies
$$
 E\left[\frac{Z(P)}{Z(q)} H(R(P))\right]\le k^{-.8} E H(P)
$$
for large $k$. Thus a stationary channel in this region reveals the entire letter, including the wildcard. The proof also gives a test with separate weights on the colours.

Write $c=k/(k-1)$. The prior inverse normalization is at most $1+c^D/k$ by the second moment bound on the number of absent colours, since its expectation is at least $kc^{-D}$. For $a\ne b$ put
$$
 f_{ab}=E\sqrt{(1-P_a)(1-P_b)}.
$$
With $t_a=1-\sqrt{1-P_a}$, one has $0\le t_a\le P_a$ and $P_a-t_a\le P_a\sqrt{1-P_a}$. Thus
$E t_a\ge E P_a-\sqrt{(E P_a)E[P_a(1-P_a)]}$ and $E t_at_b\le E[P_a(1-P_a)]$. Since $E P_a\le1/k$, these give $f_{ab}\le1-1.97/k$.

On a list of posteriors, write $M_a$ for the event of missing $a$. If the output is hard $a$ then **every** other colour $b$ occurs, whereas any other valid output misses some $b\ne a$. With $X_a=X_a(P)$ and $Z=Z(P)$,
$$
 \begin{aligned}
 \sqrt{X_a(Z-X_a)}
 &\le\sum_{b\ne a}\sqrt{\Pr(M_a\cap M_b^c)\Pr(M_b)}\\
 &\le\sum_{b\ne a}\sum_{i=1}^D
 \sqrt{P_{ib}(1-P_{ib})}\prod_{j\ne i}\sqrt{(1-P_{ja})(1-P_{jb})}.
 \end{aligned}
$$
For the second line mark a position witnessing that $b$ occurs. This uses independent draws **conditional on the posterior list**. No lower bound on $Z$ is needed, since the weighting cancels its denominator. Average using the prior inverse bound and the Poisson generating function. Each ordered pair costs at most
$$
 E\sqrt{P_b(1-P_b)}\ d
 \left(e^{d(f_{ab}-1)}+\frac c k e^{d(cf_{ab}-1)}\right).
$$
The maximum coefficient in parentheses times $d(k-1)$ is $O(k^{-.94+o(1)})$. This proves the result. At full revelation the vertex and edge likelihood ratios in the posterior functional are zero or the inverse prior normalizer, so the score is exactly $-S$. At no information it is zero.

The two contractions leave mixed channels open. In particular a small **mean** disclosure does not imply a small maximum over colours.

## Formal results

[Letters](../../../lean/lean-4.34.1/Response/ER/Letters.lean) evaluates the actual missing set for arbitrary hard probabilities with a remaining wildcard. [Marked](../../../lean/lean-4.34.1/Response/ER/Marked.lean) proves the cancellation and assigns each change of output to a second colour. [Affinity](../../../lean/lean-4.34.1/Response/ER/Affinity.lean) is the one-position recurrence. [NearReport](../../../lean/lean-4.34.1/Response/ER/NearReport.lean) gives the bound at every fixed degree for independent posterior letters drawn from any finite law satisfying the stated near-revelation moment inequalities. The limit from paired graphs and the low-information estimate in §§1–2 are separate obligations.

[The degree average](../../../lean/lean-4.34.1/Response/ER/CavityLaw.lean) allows an arbitrary joint law on posterior letters and priors. [The Poisson sum](../../../lean/lean-4.34.1/Response/ER/TiltSum.lean) and [the explicit coefficient estimate](../../../lean/lean-4.34.1/Response/ER/ChannelRate.lean) give the following finite-support result. Take $\log k\ge128$, $1.9k\log k\le d\le3k\log k$ and any finite joint distribution with $E P_a\le1/k$ and $k E P_a^2\ge .9999$ for each hard colour. If the weighted Poisson update preserves the expected value of $\sqrt{P_a(1-P_a)}$ for each $a$, every hard probability on the support is zero or one. The argument does not require equality in law. The input moment identities are explicit hypotheses.

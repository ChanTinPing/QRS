# JSP-000960 — A terminal correlation with no visible triangle to condition on

**New two-color probe, for independent review.** Take ordered disjoint uniform classes $A_0,B_0$ of equal size $s$ in the actual terminal graph, and reveal only the $A_0$-to-$B_0$ adjacency $X$. Let $\widehat q=s^{-2}\sum_{u\in A_0,v\in B_0}X_{uv}$ and use only wedges centered on the left:
$$
 W_\times=\sum_{u\in A_0}\sum_{\{v,w\}\subset B_0}
                  (X_{uv}-\widehat q)(X_{uw}-\widehat q).
$$
If $s/n^{2/3}\to \xi\in(0,\infty)$, the true conditional law in probability on the host satisfies
$$
   \frac{W_\times}{s^{3/2}\widehat q/\sqrt2}
             \ \Longrightarrow\ N\!\left(
                          -\frac{\xi^{3/2}}{3\sqrt2},1\right).
                                                               \tag{1}
$$
Under independent cross-edges at density $p\sim(2n)^{-1/2}$, the same observable tends to $N(0,1)$. Thus the TV between the full terminal masked adjacency and the bare independent model is at least $2\Phi(\xi^{3/2}/(6\sqrt2))-1-o_{\mathbb P}(1)$ when compared at the actual host density or any asymptotically equal deterministic density. For deterministic densities differing at leading order, the edge count already separates. In particular this is observable evidence of a **genuine dependence between visible edges** at this larger sampling scale, even though there are no visible triangles at all to condition on.

This does not identify the earliest such scale between the previously supported $\sqrt n$ regimes and $n^{2/3}$, does not identify the full masked model, and does not prove one must explicitly store particular hidden edges. The obstruction is a visible degree-wedge variance correction inherited from the terminal process. A model that already includes the true degree correlations is not refuted by this probe.

## 1. Mean and projections on a good host

Use the host assumptions of abe8a2f4: $q=D/(n-1)$, $D\sim\sqrt{n/2}$, $\Delta=O(D)$, $V=n^{-1}\sum_x(d_x-D)^2\sim(2/3)D$, and maximum distinct-label codegree at most $n^\zeta$ for a sufficiently small fixed $\zeta<1/12$. Write $B_{xy}=A_G(x,y)-q$ when $x\ne y$, $B_{xx}=0$, $S_x=\sum_yB_{xy}=d_x-D$. For distinct labels $(u,v,w)$ define the ordered kernel $h(u,v,w)=\tfrac12B_{uv}B_{uw}$, center slot first. All wedge sums below can use the fully ordered leaf pair because of the factor $1/2$. The full signed sum is
$$
    H_0=\sum h=\tfrac12\left(nV-\sum_{x,y}B_{xy}^2\right)
                        =-(1+o(1))\, nD/6.
$$
The sampled mean at host center $q$ is $s(s)_2 H_0/(n)_3$. It has the shift in (1) after division by $s^{3/2}q/\sqrt2$.

For each fixed projection onto $j$ of the three ordered slots (sum over the other labels, still keeping within-tuple distinctness), the sum of squares over its $j$ pinned labels is bounded as follows:
$$
 j=1:\ O(n^{5/2}),\qquad j=2:\ O(n^{2+\zeta}),
 \qquad j=3:\ O(nD^2).
                                                               \tag{2}
$$
For the first, the center projection is $\frac12(S_u^2-\sum_v B_{uv}^2)$; the leaf projection is $\frac12((BS)_v-\sum_u B_{uv}^2)$. Use row square and absolute sums $O(D)$, $\sum_xS_x^2=O(nD)$, $\max_x S_x^2=O(n)$, and $\|B\|\le O(D)$. The center-and-leaf projection is $\frac12 B_{uv}(S_u-B_{uv})$, with square sum $O(n^2)$. The two-leaf projection is $\frac12(B^2)_{vw}$ for $v\ne w$; its norm square is $O(n^{2+\zeta})$ by the fourth-trace estimate of abe8a2f4 §1. For later use the unordered-leaf full square sum is
$$
 \sum_{u}\sum_{\{v,w\}}(B_{uv}B_{uw})^2
    =\tfrac12\sum_u\left[(\sum_v B_{uv}^2)^2-\sum_v B_{uv}^4\right]
                   \sim nD^2/2 ,
$$
by degree uniformity and $\sum_{uv}B_{uv}^4=O(nD)$.

## 2. Independent categorical sampling and the Gaussian fluctuation

First independently give each label a color $A,B,$ or neither with probabilities $\pi=s/n,\pi,1-2\pi$. This is disjoint sampling but the counts are not fixed. Write $Z_{x,i}=\mathbf1_{\{x\text{ has color }i\}}-\pi$. Independent labels give orthogonal projection levels of the polynomial in these centered variables (even though the two variables at the same label are not independent). The one- and two-label levels have variances at most $O(\pi^5 n^{5/2})$ and $O(\pi^4 n^{2+\zeta})$ by (2), Cauchy–Schwarz over the finite slot types, and $\mathbb E Z^2=O(\pi)$; they are $o(n)$ at the stated scale. The cubic level is
$$
 Z=\sum_{u}\sum_{\{v,w\}}B_{uv}B_{uw} Z_{u,A}Z_{v,B}Z_{w,B}.
$$
Its variance is $(1+o(1))\pi^3 nD^2/2$, asymptotic to $(s^{3/2}q/\sqrt2)^2$. Namely equal unordered triples with the same center give the displayed square sum times $[\pi(1-\pi)]^3$. For equal triples with different centers, two pin covariances are instead $\mathbb E[Z_{x,A}Z_{x,B}]=-\pi^2$, giving relative suppression $\pi^2$; the kernel product sum is bounded by Cauchy–Schwarz and the same square sum.

The cubic method of moments of abe8a2f4 §2 works for this colored polynomial. Here are the points where the coloring could matter. A label shared only once contributes zero, independent of all the other labels. For a label of total multiplicity at least two, any mixed absolute moment of its $A,B$ factors is $O_j(\pi)$ for a fixed total order $j$. A connected cluster of $j$ wedge slots therefore has $k\le 3j/2$ labels and absolute summation cost $O_j(nD^{k-1}\pi^k)$ by the spanning tree of its union and $|B|$ row sums, independent of the color slot restrictions. For $j\ge3$ this is $O_j(n^{1/2+j/4})=o(n^{j/2})$. A two-slot cluster requires both label triples to coincide; its cross-center parts have the extra suppression just calculated. When dropping disjointness of the different Wick pairs, the newly admitted terms form a larger connected cluster and obey the same bound (independent-pair covariance factors cost at most one $\pi$ per label globally). Thus the normalized $Z$ tends to the standard normal. The random-color mean is $\pi^3 H_0$, differing from the fixed-size mean by $O(\pi^3 |H_0|/s)$, negligible here.

## 3. Fix the two class sizes; recenter

Use the same independent uniform vertex permutation to give color $A$ to its first $m_A$ labels and $B$ to its next $m_B$, where the counts have the multinomial law and are independent of the permutation. Use that order again with counts $s,s$. Off $o(1)$ failure the two boundaries move by at most $O(\sqrt s\log n)$, and both assignments give the intended marginal sampling laws. Conditional on these counts let $\epsilon=O(\log n/\sqrt s)$ be an upper bound on boundary movement divided by $s$. Each signed difference of a three-slot inclusion indicator is zero unless the tuple lies within the union of their selected ranges, of size $O(s)$, and at least one of its labels lies in one of the changed boundary strips. For two tuples sharing $k$ labels, the same is true of their union if both differences are nonzero. Thus the absolute covariance of their indicator differences is at most $C\epsilon\pi^{6-k}$. This bound also holds for the product of the means. It does not assume the overlapping roles/colors are compatible.

For explicit overlap accounting, use the ordered slots in §1 and record the exact partial bijection of common labels between two three-slots tuples. Conditional on the counts, the covariance coefficient depends only on this partial bijection by permutation symmetry. Möbius-expand it over imposed partial matchings (not requiring the other labels to differ across tuples). Each such term for $k$ imposed matches has coefficient bounded by $C\epsilon\pi^{6-k}$ since it is a signed sum of finitely many exact-pattern coefficients of size at most $k$. Its kernel-weight sum is an inner product of the two $k$-slot projections on the pinned slots, in a possibly different role order, hence bounded by Cauchy–Schwarz and (2). For $k=0$ use $H_0^2=O(n^3)$. The resulting sample-difference variance is bounded by
$$
 C\epsilon\big(\pi^6n^3+\pi^5 n^{5/2}
                         +\pi^4 n^{2+\zeta}+\pi^3nD^2\big)=o(n).
$$
Its conditional mean changes by at most $C\epsilon\pi^3 |H_0|=o(\sqrt n)$, using the explicit inclusion factors. This proves the same CLT for fixed disjoint $(s,s)$.

For the cross-edge count $E_\times$, apply the same necessary-overlap argument directly to the two-slot kernel $B_{uv}$ in the fixed-size experiment. Its empty projection is zero, its one-slot squared row-sum total $nV=O(nD)$, and its complete square sum $O(nD)$. The covariance coefficients for $k$ shared labels are $O(\pi^{4-k})$; Möbius expansion as just explained gives $\operatorname{Var}(E_\times\mid G)=O(\pi^2 nD+\pi^3nD)=O(s^2/\sqrt n)$. Its mean is $s^2q$. The exact empirical-centering change in the left wedge is $-s\binom{s}{2}(\widehat q-q)^2$: each edge appears in $s-1$ left wedges. Its expected absolute value is $O(s/\sqrt n)$, negligible at the CLT scale, and $\widehat q/q\to1$. This proves (1) as a deterministic good-host limit and hence in conditional probability for the actual terminal graph.

## 4. Bare independent reference

For independent $G_{s,s}(p)$ with $p\sim(2n)^{-1/2}$, use $p$ as center and sum independent row-wedge polynomials. Each has mean 0, variance $\binom{s}2p^2(1-p)^2$, and fourth moment $O((sp)^4)$ since $sp\to\infty$. To see the last directly, expand four wedge slots in one row: any column used just once gives zero; there are at most four distinct columns, each carrying a moment $O(p)$. Lyapunov gives the stated standard normal; the same empirical-centering estimate uses the binomial edge count and is negligible. Thresholding halfway between the means in the two limit normals gives the asserted explicit TV gap. If deterministic densities are separated by a fixed relative amount along a subsequence, normalized edge counts concentrate on distinct leading densities (or the reference tends to zero or infinity on that scale), so they already give separation.

This terminal comparison is independent of the early-window exact-time repeated-closures obstruction. The latter appears already in balanced bipartite queries on the $\sqrt n$ support, whereas the terminal wedge centered above gives a certified nonvanishing discrepancy at a larger visible scale and survives recalibrating a *single* edge activity.


## 5. Universal density quantifier and larger masks

For any deterministic sequence of independent parameters $p_n$, the critical-scale lower bound in (1) holds in probability over the true host. In any proposed counter-subsequence, choose a further subsequence along which $p_n/(2n)^{-1/2}$ has a limit in $[0,\infty]$. If that limit is 1, the same fully observable wedge and the midpoint of its two limiting normal means give the displayed lower bound. Otherwise the normalized visible edge count $E_\times/(s^2(2n)^{-1/2})$ separates with probability gap tending to one: it tends to 1 in the true law and to the different limit in the independent law (Chebyshev for a positive limit, also infinity with normalization by its own mean; Markov for zero). This is a dichotomy between a calibration test and a **within-calibration** dependence test, not a claim that the centered wedge distinguishes all miscalibrations by itself. At the randomized host-calibrated $p=q$ use just the wedge on deterministic good-host sequences.

The very same wedge separates with TV tending to one for $n^{2/3}\ll s\le n/2$. Here no CLT is needed. In the fixed disjoint sample the covariance of two disjoint ordered wedge tuples has an additional relative $O(1/s)$, since its joint inclusion probability is $(s)_2(s)_4/(n)_6$, compared to $[s(s)_2/(n)_3]^2$. For all $k\ge1$ shared labels the bounds $O(\pi^{6-k})$ and the same imposed-match expansion apply. Consequently the raw wedge variance is at most
$$
 C\bigl(\pi^6 n^3/s+\pi^5n^{5/2}+
                     \pi^4n^{2+\zeta}+\pi^3 nD^2\bigr)
      =o\bigl((s^3/n^{3/2})^2\bigr).
$$
The empty projection coefficient retains its $O(1/s)$ because the empty imposed matching is its own exact-pattern base term; all other terms are paid by their own projections. The edge-count variance bound from §3 and the empirical correction remain valid in this range. Hence $W_\times/(s^3/n^{3/2})\to-1/(6\sqrt2)$ under the true law and tends to 0 under independent matched-density sampling. Use the same leading edge calibration dichotomy for an arbitrary deterministic sequence $p_n$.

# Zigzag VIII. Closing the ordinary-graph comparison on the lower side

This note, with [V](TRANSITION-AVOIDANCE.md), [VI](LEFTOVER-PROFILES.md) and [VII](SPARSE-AND-REPAIR.md), replaces the **lower and endpoint** external inputs of [IV §1](ZIGZAG.md). The profile and conditional-moment route is based on [HHKK §§1–3](https://hexagonmath.org/pdf/2611.00582v1) and [Heckel–Panagiotou](https://arxiv.org/pdf/2306.07253v3). We use a truncated matching root directly, include V's extension factor, and give the comparison in the parameters actually needed. We still distinguish the external high-phase inputs of IV.

## 1. Root and target error

Use $L=\log n$, $A=2/\log 2$, $u_0(x)=A\log(x/(A\log x))$. On any sequence with $\phi=\{\alpha_0(n)\}$ tending to $\delta\in[0,1/3]$ take $b=\lfloor\alpha_0\rfloor-1$. On a sequence with $\phi\to1$ take $b=\lfloor\alpha_0\rfloor$ and set $\delta=0$. In both cases
$$
      \alpha_0-b=1+\delta+o(1),\quad m=\mu_b(n)=n^{1+\delta+o(1)},
       \quad c=b-1,\quad a=b+1.
$$
Use just size $b$ when $\delta<1/3$; use sizes $b,a$ when $\delta=1/3$, from either direction. Let $F_K$ be the **real graph** log sum of [IV (3)](ZIGZAG.md) with the cutoffs $s\le\lfloor .05 n/b\rfloor$ and $t\le\lfloor\sqrt n\rfloor$ (or $t=0$ in the single-size case). Let $\widehat K$ be its root near $n/K=u_0(n)$, defined arbitrarily on a vanishing exceptional event.

**Claim.** With probability tending to one,
$$
                       |\chi(G(n,1/2))-\widehat K|\le n^v,            \tag{1}
$$
where at $\delta=0$ one may take any $0<v<1/2$, at $0<\delta<1/3$ any $\max(\delta,.15)<v<1/2$, and at $\delta=1/3$ one may take $v=1/4$. In particular one may always choose $v<(1-\delta)/2$.

All candidate roots here are in the bracket of IV (4) with probability tending to one. Indeed for cap $c$ and mean $n/K=u_0(n)+O(1)$ in a small fixed neighborhood the bounded tilt and Stirling give
$$
             L_0(n,K,c)/n=(u_0(n)-n/K)/A+o(1)
$$
as in VI (11), also for real $K$ by the profile formula. The derivative is $(1+o(1))bL$, as in IV. Hence the empty-match term has its root $K_0$ with $n/K_0=u_0(n)+o(1)$. In the whole bracket, all retained residual weights have the same positive asymptotic log slope, since the residual mean stays a bounded positive distance below the cap. Furthermore, for fixed $s,t$ the matching count has expectation
$n!/(x! s! t! d_b^s d_a^t)$, $x=n-bs-at$, as the internal pair sets are disjoint. Its log plus $L_0(x,K-s-t,c)$ is at most $L_0(n,K,a)+O(L)$ by the entropy identity of IV (7), now with both added sizes. Evaluating the enlarged profile minimum at the old tilt gives $L_0(n,K,a)\le L_0(n,K,c)+O(n/b)$ by IV §2. Markov at $K_0-Cn/b^3$ for sufficiently large constant $C$, and the empty term at $K_0$, bracket the unique root with high probability. All relevant shifts of order at most $n^{.6}$ fit inside the wider bracket.

A shorter unconditional localization argument is formalized in [Location](../../../lean/lean-4.34.1/Response/Zigzag/Location.lean). Write $K=n/(b-g)$ for fixed $2\le g\le4$, $B_K=\log w_0$, and $y$ for its minimizing tilt. The endpoint mass estimate gives $2^b/(48\cdot 2^{25})\le e^y\le4b2^b$, and the extrapolated term $p_b(y)$ lies between a positive constant and $b$. Direct cancellation yields
$$
 \frac{B_K}n=-1+\frac{g(y-\log n)-\log(d_b/n^b)-\log K+1-\log p_b(y)}{b-g}
 \longrightarrow -1+\frac{g+\delta}{A}.
$$
For the single-size annealed term $A_s=\mathbb E M_s^{\rm graph}\cdot w_s$, the matching extension bound and the tangent bound with the actual residual size give
$$
 (s+1)A_{s+1}\le nb\left(\frac{n-sb}{n-(s+1)b}\right)^b A_s\le 2nb A_s
$$
throughout the original cutoff for $4b^2\le n$. Consequently each $A_s\le w_0 (2n/b)^s b^{2s}/s!\le w_0\exp(2n/b+(n/b)\log(b^2))$. Markov and the empty term put the single-size log sum between $B_K$ and $B_K+2\log(n+1)+2n/b+(n/b)\log(b^2)$ except with probability at most $1/(n+1)$. The second layer contributes $o_{\Pr}(n)$ by [the two-size estimate](REPLICAS.md#the-second-size-and-the-median).

At $g=9/4$ and $g=7/2$ the limiting signs are opposite. The mixed log sum is continuous and increases by at least the increment of $K$ on the narrow bracket, by the same tangent argument on each residue. Hence `Root.located` gives a unique zero there with high probability. `Root.gap_window` gives $b-n/\widehat K\to A-\delta$ in probability by repeating the sign argument at fixed gaps on either side. These statements locate the log-sum root independently of its comparison with $\chi$.

## 2. Removing two different tails

**Too many size-$b$ classes in a proposed coloring.** All independent $(b+1)$-sets together number at most $n^{\delta+o(1)}$ with high probability by Markov, and there is no independent $(b+2)$-set, by the consecutive size ratios. The size-$b$ matching count at $s$ with $w=bs/n$ fixed has log expectation
$$
              n[(\delta/A)w-g(w)]+o(n),\qquad
              g(w)=w+(1-w)\log(1-w).
$$
Since $g(w)\ge w^2/2$, all matchings satisfy $w<.24$ with high probability, and if $\delta\le.07$ they satisfy $w<.05$ (at $\delta=0$, $w=o(1)$ uniformly).

[Pruning](../../../lean/lean-4.34.1/Response/Zigzag/Pruning.lean) proves both exclusions as `Large.broad` and `Large.narrow` using the simpler upper bound $\delta-w\log_n(2^b)/2+o(1)$ on the first-moment logarithm divided by $s\log n$.

For $\delta>.07$, a separate unconditional bound suffices. Write $L_b(K)=L_0(n,K,b)$. By the entropy calculation in IV §3, at any deterministic $K$ in the bracket the expected number of cap-$b$ colorings with $s>.05n/b$ and $bs\le.24n$ is at most $\exp\{L_b(K)-c_1 n/b\}$ for some $c_1>0$. Indeed the size-$b$ mass differs by a constant from the optimizing proportion at most $1/26+o(1)$, and there are only $\exp(O(L^2))$ profiles. Take deterministic $K'$ in the bracket with $L_b(K')=c_1 n/(2b)+O(L^2)$, rounded to an integer. The truncated lower bound of IV §3 at $K'-n^{.6}$ gives
$F_{K'-n^{.6}}\ge L_b(K'-n^{.6})-o(n/b)>0$
with high probability. That bound uses only [I](MATCHING-COUNTS.md) and [III](INCOMPATIBLE-INSERTIONS.md), not a chromatic-number comparison. Consequently $\widehat K\le K'-n^{.6}$ with high probability. A coloring below $\widehat K$ with too many size-$b$ classes would yield one of the excluded cap-$b$ colorings at $K'$: split larger classes into sizes at most $b-1$ (two pieces per class suffice), then refine smaller classes without splitting an original size-$b$ class. The larger-class cost is $o(n^{.6})$ and at least $.76n$ vertices remain off the original size-$b$ classes. This excludes the excess range without a conditional estimate on small residues.

**A direct lower estimate at a prescribed matching size.** In [Anchor.lean](../../../lean/lean-4.34.1/Response/Zigzag/Anchor.lean) we obtain a version that avoids optimizing the profile. For $\delta>.07$ and any deterministic $K$ in the narrow bracket, simultaneously at all $s$ with $bs\le .043n$,
$$
\log(\mathbb E M_s^{\rm graph})+\ell_K(s,0)
 \le F_K+2n^{.99}
$$
with probability tending to one. In fact `Replica.Sampling.actual` gives the estimate already for the single-size log sum.

To see why these sizes are feasible, let $N=\lceil \mu_b\rceil$, $R=\log(N/n)$, and $P_j$ be the probability that $j$ independent uniform labels are pairwise disjoint. Eventually $R\ge .024b$. At $j\le s$ the one-step success probability is at least $((n-jb-b)/n)^b\ge .956^b\ge e^{-2R}$. The chord estimate of [the replica argument](REPLICAS.md) then gives $\binom Nj P_j\ge1$. Thus every such $s$ precedes the first index where the iid expected count falls below $n^{-20}$. The left-tail and variance bounds from the same argument imply that the iid mean log sum exceeds the logarithm of each of these weighted iid expectations up to $o(n^{.99})$. Indeed if a random variable has variance at most $B\ge1$ and probability at most $1/2$ of lying below or at $a$, then $a\le\mathbb EX+2B$. Here one can choose $B$ of order at most $n^{.98}$ by the parameter bounds for $\delta>.07$. Passing to graph expectations costs at most $2n^2/N$ on the log scale by the successive ratios of the two expected counts. Finally use the actual graph window from the replica argument.

**A geometric comparison using one tilt.** For integer $K$ with $b-n/K\ge2.54$ in the narrow bracket, put $s_0=\lfloor .043n/b\rfloor$. Eventually $K\le24s_0$. Fix the residual tilt $y$ at $s_0$ and use this same value for *every* larger $s$. Its gap satisfies
$$
 b-\frac{n-s_0 b}{K-s_0}=\frac{b-n/K}{1-s_0/K}\ge 2.64.
$$
Write $p_i=e^{iy}/(d_i Z_b(y))$ with the sum in $Z_b$ ending at $b-1$. The extrapolated mass $p_b$ is at most $1/24$. Here is a finite proof. If $b2^b\le 8e^y$ then $p_{b-r-1}\le 4\cdot 2^{-r}p_{b-r}$. From $r=5$ onward this ratio is at most $1/8$, so
$$
 \sum_{r\ge6}(r-2.64)p_{b-r}\le .6p_{b-5},
$$
where terms run only through $b-1$. Indeed the corresponding tail beyond $j\ge5$ is at most $.2(j-2)p_{b-j}$ by backward induction. Adding the first five terms gives a strictly negative centered moment using $p_{b-1}\ge p_{b-2}/2$, $p_{b-3}\le p_{b-2}$, $p_{b-4}\le p_{b-2}/2$ and $p_{b-5}\le p_{b-2}/8$. This contradicts the gap. Thus $b2^b>8e^y$ and for $0\le r\le4$ the reverse ratios give $p_{b-r-1}\ge 3.98\cdot2^{-r}p_{b-r}$ once $b\ge1000$. Summing the first five lower bounds proves the claim.

For $x=n-sb$, $j=K-s$, put
$$
 C_s=\mathbb E M_s^{\rm graph}\cdot\frac{x!}{j!}Z_b(y)^j e^{-xy}.
$$
Marking the last block and cancelling factorials gives
$$
 (s+1)C_{s+1}\le (K-s)p_b C_s,\qquad
 C_{s+1}\le (23/24)C_s\quad(s\ge s_0).
$$
Hence for $bs>.05n$,
$$
 C_s\le n e^{-n/(4000b)}\mathbb E M_{s_0}^{\rm graph}\cdot e^{\ell_K(s_0,0)}.
$$
[Cutoff.lean](../../../lean/lean-4.34.1/Response/Zigzag/Cutoff.lean) proves this as `Replica.Cutoff.heavy_bound`. The geometric comparison uses only a single term from the preceding estimate and skips the divergence minimization in IV.

**Excluding excess at the random integer.** The preceding two finite bounds give a direct alternative to the comparison at $K'$ above. We detail how to use them without requiring the graph log-sum estimate to hold simultaneously at all $K$.

Consider the deterministic integers $j\le n$ in the narrow bracket with gap at least $2.54$. Call an integer light if
$$
 \mathbb E M_{s_0}^{\rm graph}\cdot e^{\ell_j(s_0,0)}\le e^{4n^{.99}}.
$$
For each light integer and each $s$ beyond the cutoff, the probability of a cap-$b$ coloring with exactly $j$ classes including exactly $s$ classes of size $b$ is at most $C_s$. Indeed fix the $s$ classes, apply the marked-block bound of §5 to the remaining vertices and use independence of the two sets of internal edges. As $n/(4000b)\ge4n^{.99}+4\log(n+1)$ eventually, summing over these pairs costs at most $1/(n+1)$.

For the other integers take only the smallest, $j_*$. If there is none, omit this step. The estimate in [Anchor.lean](../../../lean/lean-4.34.1/Response/Zigzag/Anchor.lean) implies $F_{j_*}>2n^{.99}$ with high probability. Hence $j_*>\widehat K$ and the Lipschitz bound places it more than $\sqrt n$ above $\widehat K$. The slope bound used here is $n^{o(1)}$.

Start with an exact $k=\lfloor\widehat K-t\rfloor$ coloring violating the cutoff, $t=n^{v+o(1)}$, $v<1$. As in §5, split off singletons from classes larger than $b$ until none remains. This keeps all original size-$b$ classes, and costs at most the number of independent $(b+1)$-sets, at most $\sqrt n$ with high probability. The resulting integer $j$ satisfies $k\le j\le k+\sqrt n$. The root gap exceeds $2.55$ with high probability by §1, so $j$ is in the stated bracket and its gap exceeds $2.54$. Consequently $j$ must be light, which was excluded above.

[Excess.lean](../../../lean/lean-4.34.1/Response/Zigzag/Excess.lean) proves this argument as `Replica.Cutoff.excluded`. The result holds with either choice of matching layers. In particular it excludes the excess-coloring exception unconditionally, with no regularity assumption.

**Close hulls in the positive construction.** If the menu is pruned as in VI §5, deleting a single $b$-label from the menu changes the log by at most
$$
        \log\big(1+n^{-\delta+d_{\max}+o(1)}\big),\qquad
                 d_{\max}=-A\log(.95)<.15,
$$
by deleting that label in every term that uses it and applying the one-step estimate IV (5). This map is injective from those terms, even with both sizes present. There are at most $n^{\delta+o(1)}$ such labels by the overlap count at intersection $b-1$ and Markov. Thus the total change is at most $n^{\min(\delta,.15)+o(1)}$ and the root displacement is at most this bound divided by $(1+o(1))bL$. The two cutoffs remain fixed. In particular at $\delta=0$ the log cost is $n^{o(1)}$. The **conditioning** always keeps every actual label. No $a$-label is removed at the transition.

Here is a version that proves the required pruning estimate without the sharper minimum in the exponent. `Large.pruned` in [Pruning](../../../lean/lean-4.34.1/Response/Zigzag/Pruning.lean) removes all $b$-labels having a distinct visible neighbor with intersection $b-1$. The expected number of ordered pairs is at most $\mu_b bn/2^{b-3}$ by the near-diagonal slice estimate. Suppose $4t(b+1)b\le n$, true throughout the second cutoff for large $n$. In the ratio proof of [Ceiling](../../../lean/lean-4.34.1/Response/Zigzag/Ceiling.lean) use $n'=n-2t(b+1)$ as the reference size. After the insertion the actual residual size is at least $.95n-t(b+1)\ge .95n'$. Also $(n/n')^b\le2$ by Bernoulli's inequality. Thus each insertion costs at most $2C$ on the log scale, with $C$ computed at $n$. This applies simultaneously to every retained residual term, including those whose $b$-cutoff is given by the original $n$. The product of the pair expectation and $2C$ has exponent $\tau<.15$, giving a uniform log loss below $n^{.15}$ with high probability. This weaker precision suffices for (1) with any chosen $v>\max(\delta,.15)$ below the transition and $v=1/4$ at it. At the endpoint take $.15<v<1/2$ when using this version.

## 3. The uniform discrepancy at the transition

Let $H$ be the union of internal pairs of $Y$, as in V, and $\kappa=m\binom b2/\binom n2$. For $\delta=1/3$,
$$
       \max_{V\subset[n]}\left||H[V]|-\kappa\binom{|V|}2\right|
                               \le n^{1+\delta/2+o(1)}               \tag{2}
$$
with probability tending to one. Here is a direct proof using the off-diagonal covariance bound of [REPLICAS](REPLICAS.md). It is formalized in [Discrepancy](../../../lean/lean-4.34.1/Response/Zigzag/Discrepancy.lean), `Uniform.transition`. For each vertex set $V$ put $a_V(U)=\binom{|U\cap V|}2$. For a label family $S$ write
$$
 D(S)=\max_V\left|\sum_{U\in S}a_V(U)-\kappa\binom{|V|}2\right|.
$$
The centering follows by counting the labels through each pair. A label insertion changes $D$ by at most $b^2$, hence each mixed second difference is at most $2b^2$. The [Palm comparison](../../../lean/lean-4.34.1/Response/Zigzag/Compare.lean) bounds the increase in its expectation from independent indicators to the actual family by $b^2$ times the ordered off-diagonal covariance sum, or $n^{2\delta+o(1)}$.

For independent indicators, the log moment generating function of each centered sum at either sign of $t$ is at most $2m(tb^2)^2$ for $0<t b^2\le1/2$. This uses $1-p+pe^x\le\exp(px+2px^2)$ for $x\le1/2$. Sum over both signs and all $2^n$ choices, then use Jensen to obtain
$$
 t\,\mathbb E_{\rm iid}D\le(n+1)\log 2+2m(tb^2)^2.
$$
Taking $t=n^{-\delta/2}$ bounds the mean discrepancy by $n^{1+\delta/2+o(1)}$.

To pass to the union of pairs, the lost multiplicity for all $V$ is bounded by the sum of common pair counts over distinct active labels. When a pair is shared the joint visibility probability is at most twice the covariance. Thus the loss has expectation at most $n^{2\delta+o(1)}$. Markov proves (2). In particular $|\lambda_V-\kappa f|\le n^{1/6+o(1)}$ simultaneously for every $|V|\ge n/2$ and $0\le f\le nb$ by `Uniform.residual`.

## 4. Slot upper bounds, including dense hole clusters

For any residue and **any** profile with cap $c$, $x\ge(.95-o(1))n$ and $k=O(n/b)$ classes, let $h$ count internal pairs of $H$ in a uniform placement. Write $d=-A\log(x/n)$, and let $u=2$ or $u=2e^\kappa$. Uniformly,
$$
 \begin{split}
 \log\mathbb E_\pi u^h&\le n^{\max(\delta,d)+o(1)},\\
 \log\mathbb E_\pi u^h&\le \lambda_V+n^{.15+o(1)}
                                   \quad(\delta=1/3).               \tag{3}
 \end{split}
$$
Here $|\kappa|=n^{-1+\delta+o(1)}$.

To prove this, expand over marked subsets of $H$ with activity $u-1$ per selected edge. A connected support of size $j\ge2$ must be in one class; its numerator factor is $\sum_i k_i(i)_j\le k(c)_j$. For vertex-disjoint supports with total occupancy $z$ the denominator is $(x)_z$; allowing repeated class choices with the indicated individual numerators is an upper bound. First use $x^z$ in the denominator and call the resulting single-support quantities activities. The total size-two activity is **exactly** $(u-1)2 f |H[V]|/x^2=(1+O(\kappa+1/x))\lambda_V$. Its exponent is at most $\delta$.

The geometry and connected counting from V §2 apply also here with $\Delta_H\le n^{\delta+o(1)}$. Write $M$ for the largest base intersection of a support. For $M\le .55 b$ the bounded-$j$ activities sum at each $j$ to at most $n^{2-j+(j-1)\delta+o(1)}$, and for growing $j$ the additional exponent at most $.55j+o(j)$ still gives geometric decay. These bounds remain valid after fixed exponential factors $e^{O(j)}$. In particular this part for $j\ge3$ is negligible. For $M>.55b$ the inside cost is bounded by
$$
            k |Y|\binom{b+1}M(c)_M x^{-M}u^{\binom M2}.
$$
At $M=c=b-1$ this is at most $n^{d+o(1)}$, since $(c)_c\,2^{\binom c2}/x^c=(1+o(1))/\mu_c(x)$. Each of the next twenty downward steps gains $n^{-1+o(1)}$ by the consecutive ratio, and the further ones gain a fixed power. Growing $r=j-M$ exterior vertices adds a factor at most
$(O(jb\Delta_H/x)\,u^{r/2+O(1)})^r$
as before (choose neighboring support points and then the extra slots), at most $n^{-(.21-o(1))r}$. Here $u^{O(b^2)}$ differs from the corresponding power of 2 by a factor $1+o(1)$.

We justify that restoring the falling denominator does not destroy these estimates. Call a support large when $M\ge b-20$. All disjoint collections of large supports cover at most $(.24+o(1))n$ vertices with high probability. Indeed extract $b-21$ points inside one original label per support; this is possible even in a hull missing one pair. These shortened sets are disjoint, and at most one is used from any hull. Product probabilities for the original labels pay a factor $2^{O(j_0)}$ for $j_0$ labels by the geometry of VI §5. Marking the discarded points costs at most $b^{21j_0}$. The first moment upper bound for $j_0$ shortened disjoint sets is thus
$$
     (2^{O(1)} b^{21})^{j_0}\frac{m^{j_0}}{j_0!}
           \frac{(n)_{(b-21)j_0}}{(n)_{b-21}^{j_0}}.
$$
At $(b-21)j_0/n=.24+o(1)$ this has strictly negative log rate per $n$, as in §2. A larger collection contains one of that size. The discarded bounded number per support adds $o(n)$ vertices in total.

Writing $z_1,z_2$ for large and other occupancies, we therefore have
$$
             x^{z_1+z_2}/(x)_{z_1+z_2}\le e^{.15z_1+2z_2}.
$$
Indeed $g(z_1/x)/(z_1/x)<.15$ on this range (and the sum of $-\log(1-j/x)$ is bounded by the corresponding integral), and $(x-z_1)_{z_2}\ge ((x-z_1)/e)^{z_2}$. Charge an additional $e^{1/L}$ per occupied point. The modified large activities sum to at most $n^{.15+.15A+o(1)}$, and the others sum to at most $n^{\delta+o(1)}$ plus $o(1)$ since $e^{2b}$ cannot undo the twenty powers saved on near-base but nonlarge supports. Hence occupancy above $n^{.7}$ is negligible by the exponential series. Below this cutoff restore the denominator instead by $e^{O(n^{-.3}z)}$. The leading size-two activity changes by $O(\lambda_V n^{-.3})$, the others above size two sum to at most $n^{d+o(1)}$. This proves both bounds of (3).

### A finite permutation bound for placement averaging

The following variant uses a single support per block and avoids enumerating profiles. For $S\subseteq V$ take $H[S]$ to be the holes induced on $S$. Use the family $\mathcal E$ of all $S$ having no isolated vertices in $H[S]$, including the empty set. Give $\varnothing$ weight $w(\varnothing)=1$ and nonempty $S$ weight $w(S)=u^{|H[S]|}-1$. For any block $D$ we have
$$
 u^{|H[D]|}\le\sum_{S\in\mathcal E,\ S\subseteq D} w(S).
$$
Indeed the empty support and the endpoints of all edges in $H[D]$ already suffice. The leading size-two contribution is exactly $u-1$ per available pair.

Fix a partition $D_1,\ldots,D_j$ of $V$ and use a uniform permutation $\sigma$ of $V$ to form the blocks $\sigma^{-1}D_i$. For a choice $S_1,\ldots,S_j$ of supports, simultaneous inclusion requires them to be disjoint. With $z=|\bigcup_i S_i|$, the number of admissible permutations is at most
$$
 (x-z)!\prod_i (|D_i|)_{|S_i|}.
$$
Choose an injection into the corresponding block for each support. For each fixed tuple of injections, at most $(x-z)!$ permutations induce the tuple since the permutations agree on all chosen points.

Suppose that for every feasible tuple
$$
 (x-z)! \le x!\sum_a c_a\prod_i q_a(S_i)
$$
with nonnegative $c_a,q_a$. The average of the product of the block bounds, with arbitrary nonnegative block factors $d_i$, is then at most
$$
 \sum_a c_a\prod_i
 \left[d_i\sum_{S\in\mathcal E} w(S)(|D_i|)_{|S|} q_a(S)\right].
$$
The sum over all partitions is invariant under every such permutation, so this estimate applies directly to the residual first moment. [Slots.lean](../../../lean/lean-4.34.1/Response/Zigzag/Slots.lean) proves the counting and averaging formulas and the resulting sufficient condition for regularity as `Replica.Slots.assignment`, `average` and `sufficient`. The uncorrected conditional estimate supplies its law hypothesis via `single`. The transition requires the stronger law in V. The sum over supports still needs the geometric estimates above, including the treatment of disconnected supports.

### Two bounds for the falling denominator

A finite form of the occupancy argument is convenient for `Slots.sufficient`. Let $a(S)\in[0,|S|]$ count the points of a support charged at the lower rate, and suppose $a=\sum_i a(S_i)\le .255x$ for every feasible tuple. Take $0<r\le1/2$ and $\eta>0$. Use two terms in the preceding sum, with
$$
\begin{aligned}
 c_0&=1,&q_0(S)&=(e^r/x)^{|S|},\\
 c_1&=e^{-\eta xr},&
 q_1(S)&=(e^{.15+\eta}/x)^{a(S)}(e^{2+\eta}/x)^{|S|-a(S)}.
\end{aligned}
$$
In applications $xr=n^{.7}$ and $\eta=1/\log n$. To prove the bounds, pair opposite factors in the falling product, giving $(x)_z^2\ge [x(x-z)]^z$. For $z\le xr$, $1-r\ge e^{-2r}$, which gives the first term. Otherwise apply pairing to the first $a$ factors and use $1-.255\ge e^{-.3}$. For the rest, $(x-a)_{z-a}\ge ((x-a)/e)^{z-a}\ge(xe^{-2})^{z-a}$ by the binomial lower bound and the factorial estimate. Since $e^{\eta(z-xr)}\ge1$ this gives the second term.

[Occupancy.lean](../../../lean/lean-4.34.1/Response/Zigzag/Occupancy.lean) proves these estimates and `Replica.Slots.criterion`. For the uncorrected law with $u=2$, $d_i=1$ and $t\ge4$, it suffices to bound the two individual block sums by $e^\ell$ and $e^h$ respectively, with $j\ell\le t/4$ and $jh\le\eta xr$ where $j$ is the number of blocks. This gives regularity at cost $t/2$ for the given residue.

### Shortened labels without a hull assumption

The occupancy hypothesis in `Slots.criterion` has an unconditional graph proof. Set $a(S)=|S|$ if $S$ meets some member of $Y$ in at least $b-20$ points, and $a(S)=0$ otherwise. Call a label spoiled if it shares a pair with a different observed label. The joint probability of any two such potential labels is at most twice their covariance since sharing at least one pair doubles the product probability. The off-diagonal covariance estimate and Markov therefore give at most $n^{.8}$ spoiled labels with high probability. Disjoint supports of size less than $b$ cannot use the same label twice when $b>40$.

For the other supports choose $r=b-20$ points of a clean label inside each support. The resulting $r$-sets are disjoint. The corresponding original labels have pairwise disjoint internal edge sets. For $s=\lfloor .24n/b\rfloor$ the probability of such a witness of size $s$ is at most
$$
 |\mathcal M_{n,r,s}|\binom{n-r}{b-r}^{s}2^{-s\binom b2}
 \le \frac{(\mu_b b^{20})^s}{s!}
       \exp\left(-\frac{r^2 s(s-1)}{2n}\right),
$$
where $\mathcal M_{n,r,s}$ consists of all matchings of $s$ sets of size $r$. In the first moment we require only disjoint internal edge sets of the extensions, dropping all other information about the observation. The log of the upper bound divided by $s\log n$ has negative limit $\delta-.24/\log 2$. With high probability the charged supports thus use at most $b(s+n^{.8})\le .241 n$ points, less than $.255 x$ for every $x\ge .949n$. [Short.lean](../../../lean/lean-4.34.1/Response/Zigzag/Short.lean) proves this simultaneous conclusion as `Replica.Short.uniform`. This also covers a support meeting a hull of size $b+1$ in at least $b-19$ vertices when the hull contains an observed $b$-set.

### Averaging over sets of slots

Here is another way to estimate the support sums. It treats disconnected supports automatically. Let $\Omega$ be a good graph event. On it let $\mathcal B(G)$ be a family of bases from a fixed universe $\mathcal U$ of vertex sets. Assume every hole lies in a base, and that each base differs from some observed $b$-set by at most one extra vertex. Assume also the following product bound for any *distinct* $U_i\in\mathcal U$:
$$
 \Pr(G\in\Omega,\ U_i\in\mathcal B(G)\text{ for all }i)\le\prod_i p(U_i).
$$
No independence of the bases is assumed.

Fix $0\le \ell\le h$. Charge a support $S$ rate $\rho(S)=\ell$ when it meets some observed label in at least $b-20$ points, and $h$ otherwise. For $T$ of size at least two write
$$
 \tau(T)=\begin{cases}\ell& |T|\ge b-19,\\ h&\text{otherwise},\end{cases}
\qquad
 w(T)=e^{\tau(T)|T|} 2^{\binom{|T|}2}
          \sum_{U\in\mathcal U,\ U\supseteq T}p(U).
$$
For a fixed $S$ take the distinct intersections $T=S\cap U$ of size at least two over the observed bases. If $S$ has no isolated vertices in $H[S]$, these $T$ cover $S$. They also cover its holes, and $\tau(T)\ge \rho(S)$. Assign to each $T$ one witnessing base. This assignment is injective because the intersections are distinct. By the product bound and summation over assignments,
$$
 \mathbb E[\mathbf1_\Omega\mathbf1_{S\in\mathcal E}
                e^{\rho(S)|S|}2^{|H[S]|}]
 \le \sum_{\mathcal R:\,\bigcup\mathcal R=S}\prod_{T\in\mathcal R}w(T).
$$
Each family $\mathcal R$ here consists of distinct subsets of size at least two.

Multiply by $(j)_{|S|}/n^{|S|}$ and sum over $|S|\ge3$. The multiplier is at most the probability that a uniform $j$-set $J$ contains $S$. For fixed $J$ the unrestricted sum over the families is exactly $\prod_{T\subseteq J,\ |T|\ge2}(1+w(T))$, since the union recovers $S$. Subtract the empty family and all singleton families on a pair. With $W_i=\sum_{T\subseteq J,\ |T|\ge i}w(T)$, the remaining sum is at most
$$
 e^{W_2}-1-W_2+W_3\le2W_2^2+W_3\qquad(W_2\le1/2).
$$
Thus any uniform bound on the right controls the expected weighted support sum on $\Omega$. This argument counts all the masks on $j$ slots together. It neither restricts the number of connected components nor loses a factorial near $j=b-1$. [Cover.lean](../../../lean/lean-4.34.1/Response/Zigzag/Cover.lean) proves this reduction as `Replica.Cover.total`. It leaves the construction of the bases and the estimates for $W_2,W_3$ as separate steps.

### Uniform bounds on the slot sums

Take $\mathcal U=\binom{[n]}b\cup\binom{[n]}{b+1}$ and $p(U)=c2^{-\binom{|U|}2}$ with $c=n^{o(1)}$. In the next estimates only, use $a=1+\delta$ for the exponent as in Lean. Write $\mu=\mathbb E|Y|=n^{a+o(1)}$ and $A=2/\log 2$, so $b\sim A\log n$. For $|J|+d\le b$, $k\le3$, $d\le2$ and $0\le \ell\le h\le3$,
$$
 W_k\le 2c \sum_{q=k}^{b-d}
 e^{\tau(q)q}D_q,\qquad
 D_q=\mu\binom{b+1}q^2 2^{\binom q2}/\binom nq.
$$
Indeed, the sum of the payments over sets of size $r$ containing a fixed $q$-set equals $c\mu_r\binom rq/\binom nq$, with $\mu_r=\binom nr2^{-\binom r2}$ and $\mu_{b+1}\le\mu$ eventually.

For $5q\le b$, the summand without $2c$ is bounded above by $\mu ((b+1)^2 e^3 z/n)^q$, where $z=4$ for $q\le4$ and $z=2^{b/10}$ otherwise. For $5q\ge b$ put $s=b-q$. Cancelling $\mu$ against the denominator up to a factor $n^s2^{-\binom b2}$ gives the bound
$$
 (b+1)^2 e^{\tau(q)b}\left((b+1)^2 n/z\right)^s,
$$
where $z=2^{b-51}$ for $s\le100$ and $z=2^{3b/5-1/2}$ otherwise. For $s\ge20$ even the cost $e^{3b}$ is absorbed by the resulting powers. These four bounds give
$$
 W_k\le n^{\max(a-k,A\ell-d)+o(1)}.
$$
In particular for $a\le4/3$ and $d=1$, the bound on $2W_2^2+W_3$ is $o(n^{-.83})$ when $\ell=.055$, and $o(n^{-.37})$ when $\ell=.21$. [Rates.lean](../../../lean/lean-4.34.1/Response/Zigzag/Rates.lean) proves the finite estimate `Cover.sum_bound` and its exponent `Cover.bill_rate`.

### Controlling overlaps by using two adjacent sizes

Call a set *bare* if it spans at most one graph edge. For a family of $r$ sets of size at most $b+1$, let $E$ be the union of their internal pairs. The probability that all are bare is at most $[2(b+2)^2]^r 2^{-|E|}$. In fact, for each set we may specify its unique present pair or specify none. Together these choices fix all present pairs on $E$, at most $r$ in number. Even charging only for the absent pairs gives the stated bound.

For two bare $b$-sets meeting in $q$ vertices the union has $2\binom b2-\binom q2$ pairs. Sum first over the first set, then over the intersection, then over all second sets containing that intersection. By the preceding summand estimate with $k=3$ and $\ell=h=0$, the probability of some such pair with $3\le q\le b-d$ is at most
$$
 n^{a+\max(a-3,-d)+o(1)}.
$$
This tends to zero for $d=2$ when $a\le4/3$. Repeating at size $b+1$ replaces $a$ by $a-1$ and lets us take $d=1$. Thus distinct bare $(b+1)$-sets meet in at most two vertices with high probability. [Clash.lean](../../../lean/lean-4.34.1/Response/Zigzag/Clash.lean) proves the joint estimate and this general overlap bound as `Cover.simultaneous` and `Cover.no_clash`.

### Constructing the bases

Use every bare $(b+1)$-set containing an observed label, and include each observed label not contained in any such set. This covers all holes. Outside the two overlap events just estimated, distinct bases meet in at most three points. To check the only remaining case, suppose a retained $b$-set meets another base in four or more points. It then meets an observed label inside that base in at least three. They must be distinct and meet in exactly $b-1$ points. Their union spans at most one edge and hence would have excluded the retained set.

Join two bases if they share a pair. For any family of bases with maximum degree at most three in this graph, every base shares at most nine of its pairs with all other bases together. Inserting bases in succession gives
$$
 |E|\ge\sum_U \binom{|U|}2 -9r.
$$
With $c=2^{10}(b+2)^2$ the joint estimate for bare sets now gives the required product bound. [Bases.lean](../../../lean/lean-4.34.1/Response/Zigzag/Bases.lean) proves `Cover.base_covers`, `Cover.separate` and `Cover.base_moment`.

It remains to check the degree bound. On the separation event proved above, any center and three distinct neighbors form a four-set family to which the joint estimate applies, since its *internal* degrees cannot exceed three. The total payment of possible centers is $n^{a+o(1)}$. For a fixed center, sum over its pairs and then over all sets in $\mathcal U$ containing the given pair. The total payment of possible neighbors is at most $n^{a-2+o(1)}$, by the same estimate for $D_2$. Dropping distinctness after applying the joint bound, the probability of such a star is at most
$$
 n^{a+3(a-2)+o(1)}=o(1).
$$
Hence we may even impose maximum degree two on the good event. [Stars.lean](../../../lean/lean-4.34.1/Response/Zigzag/Stars.lean) proves `Cover.no_bad`, which gives the required maximum degree three and separation simultaneously for all $0\le a<3/2$.

Finally, apply Markov's inequality to the sum over all supports of size at least three, with the largest slot count $j=b-1$. With high probability the sum is at most $n^{-.82}$ at rates $(.055,.055)$ and at most $n^{-.35}$ at rates $(.21,2.06)$. Both statements hold on the same event. They are unconditional for $1\le a\le4/3$ by `Cover.no_tails` in [Tails.lean](../../../lean/lean-4.34.1/Response/Zigzag/Tails.lean).

### Restoring pairs

There is one empty contribution. Every nonempty support has at least two points, and each two-point support has exactly one marked edge. Mapping that edge back to its endpoints shows that their total number is at most $|H[V]|$. Write $x=|V|\ge.949n$ and $0\le r\le.001$. The contribution of pairs to a block of size $j$ is bounded above by
$$
 |H[V]| (j)_2 \frac{z^2}{x^2},
 \qquad z=e^r \text{ or } e^{2+.001},
$$
respectively. For larger supports we have $n/x\le e^{.054}$, so the two rates in the preceding tail bounds dominate the corresponding prices after rescaling from $x$ to $n$.

In particular, when $|Y|\le w$, the pair term is at most $D=w b^4(2e^3/n)^2$. If
$$
 D+n^{-.82}\le t/(4n),\qquad D+n^{-.35}\le .0009r,
$$
the finite permutation bound applies to every such residue with at most $n$ remaining colors and $t\ge4$, on the event of the two tail bounds and the sparse occupancy estimate. [Pairs.lean](../../../lean/lean-4.34.1/Response/Zigzag/Pairs.lean) proves both the estimate preserving the pair coefficient (`Slots.weight_bound`) and this coarse corollary (`Slots.residual_control`).

## 5. Comparison with the ordinary chromatic number

Take $K_-$ the integer part of $\widehat K-n^v/2$. A coloring with at most $\widehat K-n^v$ colors yields one with exactly $K_-$, whose large classes are in the selected sizes and obey both cutoffs, with high probability. Indeed use §2, splitting any larger classes in the single-size model at a total cost $n^{\delta+o(1)}=o(n^v)$, then refine smaller classes on the residue, whose size is at least $(.95-o(1))n$. In the mixed case there are no larger classes to split.

Given the actual family $Y$, for any fixed matching and residual profile the conditional properness probability for a placement is at most $q^{f-h}$ by Harris, and at the transition one has the sharper (2) of V. Thus after placement averaging the error over the product first moment is at most $\exp(o(n^v))$ by (3): at the transition use $u=2e^\kappa$ and cancel $-\kappa f$ against $\lambda_V$ up to (2), and at endpoints use $d=o(1)$. Summing over the $\exp(O(L^2))$ profiles and all matchings therefore costs at most $\exp(F_{K_-}+o(n^v))$ by VI §1. This tends to zero since the slope gives $F_{K_-}\le-\Omega(bL n^v)$. The large-$s$ exclusion in §2, which was unconditional, is used as a separate exceptional event, not as extra information in the conditional law. This proves the lower side of (1).

For the upper side put $K_+=\lceil\widehat K+n^v/2\rceil$. The pruned log sum is still at least $\Omega(bL n^v)$ by the slope and §2. Choose the largest term grouped by the polynomially many size types. With $N_0$ its matching count and the rounded profile on the common residue size, (1) of VII holds by the rounding error of VI §1. The actual conditional comparison of VII applies, with discrepancy (2) at the transition. Appending the matching and paying $o(n^v)$ extra colors gives the upper side of (1).

### An exact residual bound

Here is a shorter way to perform the first-moment summation. It avoids both rounding and a count of the possible profiles. Condition on the observed family $Y$ of independent $b$-sets, with $b\ge 2$. This determines every larger independent set by testing its $b$-subsets. Put $H=\bigcup_{B\in Y}\binom B2$. Given a fixed edge set $E$, write $R=E\setminus H$. Every graph with this observation and with $E$ absent has $2^{|R|}$ distinct possible extensions obtained by adding any subset of $R$. These graphs retain the observation since no edge from $H$ was added. The original graph is recovered by deleting $R$. This proves the conditional bound $2^{-|R|}$, including all dependencies arising from forbidding additional independent $b$-sets.

On a fixed residue $V$ of size $x$ let $M(V,j)$ sum $2^{-f(P)}$ over partitions into exactly $j$ nonempty blocks of size less than $b$, where $f(P)=\sum_{D\in P}\binom{|D|}2$. Mark a block and remove it. Then
$$
(j+1)M(V,j+1)\le \sum_{D\subseteq V,\ 1\le |D|< b}
 2^{-\binom{|D|}2}M(V\setminus D,j).
$$
Induction, grouping the marked block by size and using $\binom xi(x-i)!=x!/i!$, gives for every real $y$ and $x,j\ge 1$
$$
M(V,j)\le \frac{x!}{j!}Z_b(y)^j e^{-xy}
\le x\exp\{g(x)-g(j)+j\log Z_b(y)-xy\},
\qquad g(z)=z\log z-z.
$$
Here $Z_b(y)=\sum_{1\le i<b}e^{iy}/(i!\,2^{\binom i2})$. The last step uses the elementary log-factorial bounds of VI. If within every fixed $f$ the placement average of $2^h$ is at most $e^r$, the conditional probability of admitting any such partition is at most $e^r M(V,j)$ by the union bound. An estimate uniform over profiles suffices by averaging over profiles at fixed $f$. At the transition apply the same summation directly to the corrected conditional probabilities from V.

[Residue.lean](../../../lean/lean-4.34.1/Response/Zigzag/Residue.lean) proves the finite conditioning, marked-block induction, log-factorial comparison and reduction to placement averages in `Replica.Residue`. The slot estimates above suffice for the single-size lower bound derived below. The sharper transition correction is handled separately below.

### Adaptive choice of the integer

Set $k=\lfloor\widehat K-t\rfloor$ with $t\ge0$ and $4(t+1)b^2\le n$. Assume $b\ge 50$ and the cutoff $m_+$ on $(b+1)$-sets satisfies $20m_+(b+1)\le n$. On the root event the slack in the bracket puts $k$ inside the same narrow interval of admissible parameters. The unit lower bound on the slope already gives $F_k\le-t$.

For each allowed pair of matchings write $V$ for the remaining vertices and $j$ for the remaining colors. Call the observation regular at $(k,r)$ when, for **every** such pair, the sum of the actual conditional survival probabilities over the residual partitions is at most $e^r M(V,j)$. Use the bound above with the stationary tilt for this pair and sum over the pairs. Given a regular observation, the probability of admitting an exact $k$-coloring of the allowed form is at most
$$
n e^{r+F_k}\le n e^{r-t}.
$$
The integer $k$ is fixed on each observation fibre. Summing over the fibres proves the same upper bound for the joint event of root validity, regularity and existence of the coloring. There is no union bound over choices of $k$ and no further conditioning on typical properties of the coloring.

[Conditional.lean](../../../lean/lean-4.34.1/Response/Zigzag/Conditional.lean) proves this last bound as `Replica.Residue.at_lower` under the explicit slope hypothesis `Mixed.steep`. It uses the actual mixed partition function, including both cutoffs. The probability of irregular observations must still be estimated separately.

### Passing from $\chi$ to exact colorings

For $z=b$ in the single-size case and $z=b+1$ in the two-size case, begin with a minimum coloring. The number of additional colors needed to cap the classes at $z$ is at most the number of independent $(z+1)$-sets. Indeed, while some class is too large, split off one vertex as a singleton. This strictly decreases the number of $(z+1)$-sets contained in single color classes. Each such set was independent in the original graph. As long as the resulting number of classes is at most $k\le n$, split further to obtain exactly $k$ classes without increasing the cap.

Assume $\chi\le\widehat K-2t$ and at most $t$ independent $(z+1)$-sets. In the two-size case also assume at most $m_+$ independent $(b+1)$-sets. The procedure succeeds with $k=\lfloor\widehat K-t\rfloor$. Unless there is an exact $k$-coloring violating the cutoff on the number of $b$-classes, it gives the required matching pair and residual partition. Consequently the preceding bound $n e^{r-t}$ holds for the joint event consisting of these assumptions, root validity, regularity, and absence of such a cutoff violation. [Refinement.lean](../../../lean/lean-4.34.1/Response/Zigzag/Refinement.lean) proves this as `Replica.Residue.chromatic`, starting from the ordinary chromatic number. The cutoff exception is a separate graph event and does not enter the conditional law.

[Below.lean](../../../lean/lean-4.34.1/Response/Zigzag/Below.lean) removes root failure and the large-class count conditions from this estimate. For $t=n^{v+o(1)}$, with $v<1$ and $v>\delta$ for a single size or $v>0$ at the transition, the probability of
$$
\chi\le \widehat K-2t,\qquad
\text{regularity at }(k,t/2),\qquad
\text{no cutoff violation at }k
$$
tends to zero. This uses one or two consecutive size ratios for the counts, followed by Markov's inequality and $n e^{-t/2}=o(1)$. For $\delta\le .07$ the no-violation condition also drops out by the first moment for matchings. The precise results are `Replica.Residue.low_single`, `low_transition` and `low_sparse`. The exclusion in §2 removes the cutoff condition for all phases considered here. The resulting `Replica.Residue.single_bound` and `transition_bound` in [Excess.lean](../../../lean/lean-4.34.1/Response/Zigzag/Excess.lean) leave only the irregular event for this side. The upper side of (1) requires a separate existence argument.

### Unconditional lower comparison for one size

Set $r=n^{-.3}$ and $t=n^{v+o(1)}$ for $\max(\delta,.18)<v\le .5$. Take $w=n^{(2+\delta+v)/2}$ in the pair estimate. Markov's inequality gives $|Y|\le w$ with high probability. The resulting $D$ is $o(t/n)$ and $o(r)$, so both inequalities there apply. Indeed every allowed residue has at least $.949n$ points if $1000m_+(b+1)\le n$, and the nonnegative integer $k$ defined above is at most $n$, including when the root was set to zero. This removes irregular observations from the lower comparison in this range.

Thus in the single-size case, including both endpoints,
$$
  \Pr(\chi\le \widehat K-2t)=o(1).
$$
For $\delta<1/3$ this gives a power saving over $(1-\delta)/2$. [SingleSide.lean](../../../lean/lean-4.34.1/Response/Zigzag/SingleSide.lean) proves this directly for the ordinary chromatic number as `Replica.Residue.lower_single` and `Replica.Root.single_side`. The theorem `Replica.Root.single_of_above` reduces the two-sided comparison at these exponents to the upper side alone. At $\delta=1/3$, `Replica.Residue.lower_mixed` applies with $m_+=\lfloor\sqrt n\rfloor$ and $1/3<v\le.5$. The upper comparison remains to be formalized.

### Unconditional lower comparison at the transition

The cancellation in [V](TRANSITION-AVOIDANCE.md#cancellation-in-the-residual-placements) gives the sharper result. Set $|Y|\le n^{1.36}$, $D\le n^{.7}$ in V, $W=n^{.2}$ for the discrepancy, $z=n^{-.85}$ per block and $r=n^{-.3}$. The error $\tau$ has upper bound $n^{1/30+o(1)}$, so $2b\tau\le zn$. The remaining small-price error is bounded by
$$
 z+(4r\kappa+2W/n)b^2+n^{-.82}=n^{-.8+o(1)}.
$$
This is at most $t/(4n)$ for $t=n^{v+o(1)}$ whenever $.2<v<1$. The large-price error is at most $.0002r$ by the coarse bound. All the graph conditions in this argument hold simultaneously with high probability. Consequently with $m_+=\lfloor\sqrt n\rfloor$,
$$
 \Pr(\chi\le \widehat K-n^{1/4})=o(1).
$$

[Critical.lean](../../../lean/lean-4.34.1/Response/Zigzag/Critical.lean) proves this as `Replica.Root.critical_side`. The combined theorem `Replica.Root.lower_side` gives a lower comparison with a power saving for every $1\le 1+\delta\le4/3$, using a single size below the transition and two there. This includes both endpoints. `Replica.of_three` now takes just the upper comparison on these phases (`AboveComparison`) and the two high-phase approximations. The ordinary-graph lower comparison no longer occurs among the inputs.

## 6. Endpoint drift and the lower zigzag

For $0<\delta\le1/3$ apply [III (5)](INCOMPATIBLE-INSERTIONS.md) with the residual weights and use the median-root inversion of IV §4, now directly at the truncated root. This gives the upper and lower window exponents $(1-\delta)/2$ for the chromatic number by (1).

At either endpoint the upper window follows from independent vertex batches as in IV §5. For the lower window fix deterministic $K$ anywhere in the bracket and plant a uniform independent $b$-set by removing its edges. The graph law changes in total variation by at most $O(m^{-1/2})$ since the density ratio is $|Y|/m$ and $\operatorname{Var}|Y|=O(m)$ by the two-label estimate III (2). The planting never decreases $F_K$. On the event in §2 of $bs=o(n)$ for all actual matchings and $|Y|\le 2m$, a fresh uniform $b$-set is disjoint from any particular such matching with probability $n^{-o(1)}$ or greater, and is already known with probability at most $2m/\binom nb=n^{-\omega(1)}$. The cutoff has room for one insertion, and its weight ratio is at least $n^{-o(1)}$ uniformly by IV (5). Averaging over the current weighted matching law therefore gives
$$
       \mathbb E[\min(1,F_K^{\rm planted}-F_K)\mid G]\ge n^{-o(1)}.
$$
Indeed for each new label the eligible fraction of matching mass is in $[0,1]$, and the extra terms from adjoining that label are distinct. Apply this drift to the clipped function $s\mapsto\min(h+1,(s-z)_+)$, whose change for $F_K\in[z,z+h]$ is at least the displayed truncated increment. Total variation bounds the expected change by $O((h+1)/\sqrt m)$. Hence the maximum interval mass tends to zero for $h=n^{1/2-\epsilon}$, any fixed $\epsilon>0$. Root inversion by the upper slope and (1) yield the endpoint lower windows.

This proves both sides for every limiting phase in $[0,1/3]\cup\{1\}$ without using a black-box coloring comparison. It does not on its own replace the upper-interior normal comparisons of IV §5.

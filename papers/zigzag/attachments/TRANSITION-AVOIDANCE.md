# Zigzag V. A conditional avoidance calculation at the transition

This expands and, for the single-term normalization, modifies the calculation used in [HHKK v1](https://hexagonmath.org/pdf/2611.00582v1#page=5), pp. 5, 8, at $\phi\to1/3$. It is a **local** calculation, not a claim to have independently audited all other comparisons in [IV](ZIGZAG.md). An extra normalization occurs because every exposed independent class of size $c=b-1$ must have no extension by a single vertex, except for already recorded labels. Its log magnitude is only $O(\log n)$, but it cannot be discarded at relative accuracy $1+o(1)$.

Use $p=q=1/2$, $L=\log n$, $b=\lfloor\alpha_0\rfloor-1$, $Q=\binom b2$, $m=\binom nb q^Q=n^{4/3+o(1)}$, $\kappa=mQ/\binom n2=n^{-2/3+o(1)}$. The exact family $Y$ of independent $b$-sets reveals the internal pairs $H$ of its members absent. On all other pairs use the product law conditioned on $D$, the event that no further $b$-set is independent. All bounds below hold on a single event of probability $1-o(1)$ in $Y$. In particular, an adaptive choice of residue $V$ is permitted.

## 1. Statements

Let $V$ be a residue of size $x\ge(.95-o(1))n$, with $N=\binom x2$; let $\pi$ be a partition of $V$ into classes of sizes at most $c$, $I_\pi$ its internal pairs, $f=|I_\pi|$, $h=|I_\pi\cap H|$, $k_c$ the number of size-$c$ classes. Define
$$
 \theta=f/(qN),\quad W_V=\exp\{\theta(M_V-pN)\},\quad
 B=p f^2/(qN),\qquad
 \lambda_V=f|H[V]|/N,\qquad \xi=k_c(n-c)q^c,                  \tag{1}
$$
where $M_V$ counts present edges. All logarithms are natural. $\xi=\Theta(L)$ for $k_c\asymp n/L$, since $q^c=\Theta(L^2/n^2)$. We use $\mathbb E_Y$ for graph expectation conditional on $Y$.

For every partition, including those on smaller residues,
$$
 \Pr_Y(\pi\text{ proper})\le q^{f-h}\exp\{-\kappa(f-h)+o(1)\}.       \tag{2}
$$

Call a partition admissible if it uses at most $n^{2/5}$ internal holes (pairs of $H$), at most one per class and per supporting base as defined below, and does not use a missing hull pair. For any fixed profile the uniform placement measure satisfies
$$
 \mathbb E_\pi[\mathbf1_{\rm adm}2^h]=(1+o(1))e^{\lambda_V}.
$$
On admissible partitions,
$$
 \mathbb E_Y[\mathbf1_{\pi\ {\rm proper}}W_V]
  \le q^f2^h\exp\{-B/2-\lambda_V-\xi+o(1)\}.                       \tag{3}
$$
This holds with equality up to the indicated error after dropping $o(1)$ mass under the normalized admissible placement measure weighted by $2^h$. The upper bound is uniform, not just an average. The same assertion for $W_V^\ell$, $1/2\le\ell\le2$, replaces $-B/2-\lambda_V$ by $B(\ell^2/2-\ell)-\ell\lambda_V+(\ell-1)\kappa f$.

For two admissible partitions of the same profile on $V,V'$, put $C=V\cap V'$, $N_C=\binom{|C|}2$, $g=|I_\pi\cap I_{\pi'}|$, and $f_{1,C},f_{2,C}$ their respective numbers of internal pairs in $C$. Suppose the nontrivial intersection cells (of size at least two) have at most $n^{9/20}$ vertices in total. Then
$$
 \begin{split}
 \mathbb E_Y[\mathbf1_{\pi,\pi'\ {\rm proper}}W_VW_{V'}]
 \le{}&q^{2f-g}2^{h+h'}\exp\{-B-\lambda_V-\lambda_{V'}-2\xi\\
 &\hspace{20mm}-p\theta(f_{1,C}+f_{2,C}-2g)+pq\theta^2 N_C+o(1)\}.
 \end{split}                                                       \tag{4}
$$
Thus the extension normalizer cancels from the sparse second-moment ratio. Without the cell-count hypothesis one may drop $-2\xi$ and add $\kappa g$ on the right in the exponent. When only one weight is kept, conditional on that partition being proper under its weighted law the cost of imposing the other partition is at most $q^{f-g-h'}$: the remaining law is a positively tilted product law conditioned on an increasing event in present edges.

## 2. Geometry and the size of the list of possible extra labels

The needed geometry is recorded here with counting details. Merge the $b$-sets meeting in $b-1$ points into a hull of size $b+1$. Such a hull is complete in $H$ or has just one missing pair; in the latter case that pair has to be **present** in the exact conditional graph. Bases are the hulls and the remaining single labels.

With high probability there are at most $n^{4/3+o(1)}$ labels and $n^{1/3+o(1)}$ hulls. The components for pair-overlap among bases consist of a single hull or at most three single labels meeting pairwise in at most two points. To see this, use the two-label count of [III §2](INCOMPATIBLE-INSERTIONS.md). Intersections $3,\ldots,b-2$ have total expectation $o(1)$ by the same ratio with these endpoints, and intersections $b-1$ have total expectation $n^{1/3+o(1)}$. Given two such close labels, an additional label not contained in their union that meets the union in at least two points has conditional expected count at most
$$
 \sum_{j=2}^{b-1}\binom{b+1}j\binom n{b-j} q^{Q-\binom j2}
 \le n^{-2/3+o(1)}
$$
by the same endpoint bounds. A connected list of four ordinary labels has first moment at most $m(n^{-2/3+o(1)})^3=o(1)$: grow a spanning tree, paying at most three restored pair probabilities at each step. Distinct components have disjoint required pair sets, so product probabilities apply to any specified witnesses from different components. Restrictions enforcing disjointness may then be dropped from numerical upper bounds.

We also use the following simultaneous facts:
* $\Delta_H\le n^{1/3+o(1)}$. Indeed $r$ distinct components incident with a vertex supply $r$ label representatives, costing at most $(mb/n)^r/r!$, and each component contributes $O(b)$ neighbors there.
* Every vertex outside a base has boundedly many neighbors in it. For a designated base and exterior vertex, each further component realizing such an adjacency costs at most $O(mb^3/n^2)=n^{-2/3+o(1)}$. Ten distinct components suffice for the union bound. Each contributes boundedly many neighbors by the intersection bounds, also for the base's own component.
* For every pair of vertices the common neighbors outside the bases containing both are bounded in number. A witness through two distinct components costs at most $O(n(mb^2/n^2)^2)=n^{-1/3+o(1)}$ for fixed endpoints. Ten witnesses using disjoint components are excluded simultaneously. A single component touching both endpoints costs $n^{-2/3+o(1)}$ (one label through both, or a connected list of at most three through them, by symmetry of the union and the preceding tree count), so there are boundedly many such components; within each, common neighbors outside the supporting bases lie in intersections of distinct bases and are bounded. For the two-component witnesses a fixed component participates in boundedly many choices of the central vertex, by the exterior adjacency bound applied to its bases, excluding supporting bases. Greedy extraction now suffices.
* The graph of pairs supported by more than one base has bounded maximum degree. Each incident nontrivial ordinary component through a fixed point costs $n^{-1/3+o(1)}$, by the ordinary pair count and symmetry, and supplies at most three multiply supported pairs.

For a $b$-set $T\notin Y$ let $h_T=|H[T]|$ and $p_T=q^{Q-h_T}$. For any graph $F$ on the free pairs with $\Delta_F=O(b)$ and containing no missing hull pair we claim
$$
 \sum_{T\notin Y:h_T>0}p_T\le n^{2/3+o(1)},\qquad
 \sum_{T\notin Y:h_T>0,\ |F[T]|>0}p_T=o(1).                      \tag{5}
$$
Here and below claims with $F$ need no separation between its edges.

For the proof sample a uniform $b$-set and expand $2^{h_T}-1$ over nonempty marked subsets of $H[T]$. For $h_T>0$ this controls $2^{h_T}$ within a factor two. A connected marked support on $j$ vertices pays $(b)_j/(n)_j$ for inclusion, and its mark multiplicity is at most $2^{e_H}$, with $e_H$ the number of edges induced on the support. Disjoint support costs multiply as upper bounds, by sampling without replacement. Put $M$ equal to the maximum intersection of this support with a base. Summing the common-neighbor bounds gives
$$
 2e_H^2/j-e_H\le M e_H+O(j^2),\qquad e_H\le Mj/2+O(j^{3/2});
$$
multiply supported pairs contribute at most $O(j^2)$ by their degree bound. For $M\le .55b$ the number of connected supports is at most $n(4\Delta_H)^{j-1}$ by ordered rooted trees. Thus the summed activity at fixed $j$ is at most $n^{-(2/3)(j-1)+o(1)}$ for bounded $j$, and $n^{-(2/3)(j-1)+.55j+o(j)}$ for growing $j$. In particular $j\ge4$ contributes $n^{-2+o(1)}$ in this range.

For $M>.55b$ the inside activity is bounded by
$$
 |Y|\binom{b+1}M (b)_M 2^{\binom M2}/(n)_M.
$$
This is $n^{o(1)}$ at $M=b$ and decreases by a factor $n^{-1+o(1)}$ at each of the first two downward steps; further steps decrease it by at least a power of $n$ since $2^{.55b}=n^{1.1+o(1)}$. Adding $r=j-M$ outside vertices by connected growth costs at most
$$
 \big(O(j b\Delta_H/n) 2^{r/2+O(1)}\big)^r
$$
by the exterior adjacency bound. This is $n^{-2/3+o(1)}$ for $r=1$ and at most $n^{-(.21-o(1))r}$ in general. A support with $M=b$ forces $T$ to be a label or part of a hull; the nonlabels here cost at most $n^{1/3+o(1)}$ in the original sum and never meet $F$. Thus, excluding these, size two gives activity $n^{-2/3+o(1)}$, size three $n^{-4/3+o(1)}$, and size $b-1$ inside a base $n^{-1+o(1)}$. All other connected activities sum to at most $n^{-5/3+o(1)}$. Explicitly, for $M=b-1$ only $r=0,1$ are possible; $r=1$ gives $n^{-1-2/3+o(1)}$. For $.55b<M\le b-2$ the inside factor alone is at most $n^{-2+o(1)}$, and the outside factors for $r\ge0$ sum to $1+o(1)$. For $M\le .55b$ and $j\ge4$ the previous $n^{-2+o(1)}$ applies. Multiplying the exponential series of activities minus one by $m$ proves the first estimate.

For the second, requiring an $F$-edge touching a vertex outside the supports gains $n^{-1+o(1)}$ from uniform completion. It remains only to consider supports of total activity at least order $n^{-4/3-o(1)}$, by the same convergent series. A pair or a single large inside support cannot contain such an edge. In a size-three support an $F$-edge closes a two-edge path; there are $O(|F|)$ possibilities by the common-neighbor bound, giving activity $n^{-2+o(1)}$. For two pair supports joined by $F$, choose the joining edge in $|F|$ ways and one hole-neighbor of each endpoint in at most $\Delta_H^2$ ways; inclusion of the four distinct vertices costs $(b)_4/(n)_4$. This gives activity $n^{-7/3+o(1)}$. The remaining products of at least two components cost at most $n^{-5/3+o(1)}$ altogether, since a pair and a large inside component already give $n^{-2/3-1+o(1)}$, and three or more components give $n^{-2+o(1)}$. Thus the second sum in (5) is at most $m n^{-5/3+o(1)}=n^{-1/3+o(1)}$, even after multiplication by $Q$.

## 3. Conditional hazards, with no volume error

Let $\mathbb P_{\mathbf t}$ be the product law on free pairs with present odds multiplied by $e^{t_e}$, $0\le t_e\le O(L/n)$. Specifying absences on any $O(b^2)$ free pairs changes their product probability by a relative $O(L^3/n)$ from the untilted value. We first prove
$$
 \log \frac{\mathbb P_{\mathbf t}(D)}{\mathbb P_{\mathbf0}(D)}
                        =p\kappa\sum_{e\notin H}t_e+o(1).             \tag{6}
$$
We use the following elementary conditional hazard bounds for product absence events $A_i$. Conditional on avoiding a list of other events, the probability of $A_i$ is at most its product probability by Harris, and is at least
$$
 \Pr(A_i)-\sum_{j:\,A_j\text{ shares a free pair with }A_i}\Pr(A_i A_j),
$$
where the sum is over the list. Indeed first condition on avoiding just the nonneighbors, preserving $\Pr(A_i)$, subtract the neighboring hits by the union bound and Harris, then use a denominator at most one.

For a free edge $e$, let $\eta_e$ be the conditional probability of some further label through $e$ if it were absent, conditioning on no further labels avoiding that pair. If $p_e,q_e$ denote the two tilted probabilities, the derivative of $\log\mathbb P_{\mathbf t}(D)$ in $t_e$ equals $p_eq_e\eta_e/(1-q_e\eta_e)$, by exposing this coordinate last. We have
$$
                    \sum_{e\notin H}|\eta_e-2\kappa|\le n^{2/3+o(1)}.
$$
For the upper estimate use the union bound and Harris, summing (5) with at most $Q$ choices per label. For the lower retain only candidates with no $H$-pair, losing at most the same total mass (fully forced labels do not involve $e$). For the hazard errors sum over one arbitrary further label $T$ and another, hole-free candidate $S$ meeting it in $j\in[2,b-1]$. For fixed $T$ the sum of $q^Q 2^{\binom j2}$ over these $S$ is at most $n^{-2/3+o(1)}$ by the two-label bound. Multiplying by $\sum p_T\le O(m)$ and $O(Q)$ covers both the conditioning list and earlier candidates through $e$; deleting the required pair changes the joint bound by at most a factor two. The $O(L^3/n)$ relative change is harmless. The derivative is uniformly Lipschitz in $\eta_e\in[0,1]$, and its value at $2\kappa$ is $p\kappa+O(\kappa^2+\kappa L/n)$. Integrating proves (6).

For forcing the free pairs $F$ absent, divide **both** avoidance probabilities by the probability of $D_0$, avoidance of the candidates not using any $F$-pair. This event does not see the forced coordinates. Call a candidate generic if it has no $H$-pair and exactly one $F$-pair. In the denominator (no forcing), given $D_0$, the log probability of avoiding the rest is
$$
                             -\kappa|F|+o(1).                       \tag{7}
$$
Indeed the total generic product mean is $\kappa|F|+o(1)$: the total contribution of $H$-touching candidates through $F$ is $o(1)$ by (5) (the proof saves a power even after multiplication by $Q$), and two $F$-pairs cost at most $m n^{-2+o(1)}$ by $\Delta_F=O(b)$. The nongeneric product mean in this denominator is $o(1)$. The lower probability bound follows by Harris and the product of individual avoidance probabilities. For the upper probability bound order the generic candidates after $D_0$ and use the conditional hazard lower bound above. The same argument works with $F$ forced, when the generic mean is $2\kappa|F|+o(1)$.

Here is the key saving in both upper bounds. Generic against generic costs $O(n^{1/3+o(1)} n^{-2/3+o(1)})=o(1)$ by the two-label bound, also after deleting one pair per event. Against a fixed $T$ from $D_0$ one gains a **further** $n^{-1+o(1)}$ in the two-label bound: conditional on intersection size $j$ and the prescribed points of $T$, the remaining $b-j$ random points must realize an $F$-pair since $T$ has none. Consequently the total cost is at most $O(m)n^{-2/3-1+o(1)}=o(1)$. The conditional hazards apply to all generic events even when some of the terms in $D_0$ individually have large probabilities.

Subtracting (7) now gives
$$
 \log\frac{\mathbb P_{\mathbf t}(D\mid F\text{ absent})}
                {\mathbb P_{\mathbf t}(D)}
                   \le -\kappa |F|+o(1).                           \tag{8}
$$
When the numerator is zero take its log as $-\infty$; this applies in particular if $F$ contains a missing hull pair. Equation (2) follows.

### A direct upper estimate for the untilted first moment

For the lower comparison in VIII, an error of $o(n^{1/4})$ in the exponent suffices. Here is a shorter calculation at that precision, which also gives an exact finite inequality. Let $F$ consist of the free pairs required absent, and order the generic candidates $S$ arbitrarily. For every $b$-set $T$ put $p_T=2^{-|I_T\setminus H|}$ with $I_T=\binom T2$. Write
$$
 L(S)=\sum_{T\ne S,\ |S\cap T|\ge2}2p_T2^{\binom{|S\cap T|}2}.
$$
Given $Y$, process the generic candidates successively. Keep graphs in which every processed $T$ has at least one present pair of $I_T\setminus F$. At every step, adding any set of free pairs preserves the conditions. Thus a particular set of $r$ free pairs is absent with probability at most $2^{-r}$ on the current list, by counting extensions.

For the next $S$ let $e$ be its unique $F$-pair and put $A=I_S\setminus\{e\}$. In at least half the graphs on the list, $e$ is present. Delete $A$. If a graph with $e$ present falls off the list, some $T\ne S$ meeting $S$ in at least two vertices must have lost its last required present pair. For this to happen all pairs of $I_T\setminus(H\cup A)$ must have been absent, with the possible exception of the one $F$-pair when $T$ was already processed. The fraction lost is therefore at most $L(S)$. Each resulting graph has at most $2^{Q-1}$ preimages. Thus a fraction at least $2^{-Q}(1-2L(S))$ of the current list already misses $A$ and is removed when processing $S$. This counting argument works even for an empty list.

If $F$ is absent, every generic candidate must satisfy the additional condition. Apply the free-pair bound once more on the final list. Multiplying the successive factors and using $1+z\le e^z$ gives
$$
 \Pr_Y(F\text{ absent})\le
 2^{-|F|}\exp\left\{2^{-Q}\sum_{S\text{ generic}}(2L(S)-1)\right\}.
$$
[Hazard.lean](../../../lean/lean-4.34.1/Response/Zigzag/Hazard.lean) proves this inequality as `Replica.Hazard.conditional`. The estimates on the exponent are a separate step. This argument uses the original conditional graph law and does not address the positive edge tilts.

### A product estimate for the first bound of (5)

For the untilted upper estimate alone one can avoid the common-neighbor and connected-support estimates. Work on the good event of [VIII `4](LOWER-COMPARISON.md#constructing-the-bases), with the product bound for bases proved there. Write $a=1+\delta$ for the exponent of $m$ in this calculation. Fix a $b$-set $T$ and use
$$
 z(U)=\mathbf1_{U\ne T}\left(2^{\binom{|U\cap T|}2}-1\right).
$$
If $T\notin Y$, no base equals $T$. When $h_T>0$ the product $\prod_{U\in\mathcal B(G)}(1+z(U))$ is at least $2^{h_T}$, since the bases cover all holes. Consequently twice the product minus two bounds $2^{h_T}\mathbf1_{T\notin Y,\ h_T>0}$ in every case. Expand over nonempty subfamilies. The expectation of the product minus one restricted to the good event is at most
$$
 \exp\left(\sum_{U\in\mathcal U} z(U)p(U)\right)-1.
$$
Here $p(U)=c2^{-\binom{|U|}2}$ is the payment from VIII. Intersections of sizes $2$ through $b-1$ contribute at most $n^{a-2+o(1)}$ to the exponent there, by the truncated slot estimate in VIII. The only other contribution is at most $c(b+1)\mu_{b+1}/m=n^{-1+o(1)}$ from supersets of size $b+1$. Multiplication by $2^{-Q}$, summation over $T$ and Markov's inequality give
$$
 D=\sum_{T\notin Y,\ h_T>0}p_T\le n^{2a-2+\epsilon}
$$
with high probability for every fixed $\epsilon>0$.

Let $B=2^{-Q}\#\{S\text{ generic}\}$. For the hole-free terms in $L(S)$ sum over $T$ first. For the other terms sum over $S$ first, noting that no member of $Y$ can share a pair with a generic $S$. The same truncated slot sum bounds each inner sum after the exchange, giving the exponent bound $-B+4(B+D)n^{a-2+o(1)}$. [Dirt.lean](../../../lean/lean-4.34.1/Response/Zigzag/Dirt.lean) proves `Hazard.dirt_rare` and `Hazard.debit_bound`. This suffices for a power-saving error once $B$ has been compared with $\kappa|F|$. The sharper mixed estimate in (5) remains relevant for the relative second moment.

### Counting the generic candidates

Take $F=I_\pi\setminus H$, with $k\le n$ blocks. Counting all incidences of $F$ with $b$-sets gives $\kappa|F|$ after multiplication by $2^{-Q}$. Every incidence of a pair $f$ in a nongeneric set has a second pair $e\ne f$ in $F\cup H$. For fixed $e$, at most $2b^2$ choices of $f\in F$ meet it, since each endpoint lies in at most one class. The remaining choices number at most $nb^2$. The set must contain at least three or four prescribed points respectively. Hence
$$
 0\le \kappa |F|-B\le |F\cup H|\,m
     \left(2b^2(b/n)^3+nb^2(b/n)^4\right).
$$
[Generic.lean](../../../lean/lean-4.34.1/Response/Zigzag/Generic.lean) gives this bound as `Hazard.budget_bounds` and combines it with the preceding estimate as `Hazard.upper`. In particular, at $a=4/3$, using $|Y|\le n^{1.36}$ and $D\le n^{.7}$, the total additive error in the exponent is $O(n^{.04})$.

### Cancellation in the residual placements

Write $c=\kappa$ in this calculation, $x=|V|$, $k$ for the number of residual blocks, and $\tau$ for the error just bounded. Take $z$ with $2b\tau\le zn$. Since $bk\ge x\ge n/2$, the conditional survival bound for a partition with $f$ internal pairs of which $h$ are holes is at most
$$
 2^{-f}e^{zk-cf}(2e^c)^h.
$$
This suggests giving each block of size $j$ the additional multiplier $e^{z-c\binom j2}$ and using mark activity $(2e^c)^m-1$ on a nonempty support with $m$ holes. For support size $s\le j<b$,
$$
 (2e^c)^m-1\le(2^m-1)e^{2cm}\le (2^m-1)e^{rs/2}
 \qquad(cb\le r/2).
$$
Use the denominator estimate of VIII at half of each of the two slack parameters $r$ and $.001$. With $r\le.001$ the factor $e^{rs/2}$ fits inside the original prices, so all previous support estimates still apply.

Assume the discrepancy of VIII `3 is bounded by $W$. Apply it with multiplier $n$ to see that $|H[V]|/\binom x2\le c+W/n$. For the small price the pair contribution is at most
$$
 |H[V]|(j)_2 e^{2r}/x^2
 \le c\binom j2+(4rc+2W/n)b^2,
$$
using $e^{2r}\le 1+4r$. The block multiplier cancels the leading term after $1+y\le e^y$. For the large price the coarse pair estimate continues to suffice. [Cancellation.lean](../../../lean/lean-4.34.1/Response/Zigzag/Cancellation.lean) proves the resulting finite residual estimate as `Hazard.control` under the explicit inequalities in `Hazard.Ready` and graph conditions in `Hazard.Typical`.

## 4. Extension stars in the forced numerator

Now take $F$ to be the free internal pairs of one admissible partition, or the union for two admissible partitions satisfying the cell-count hypothesis. In (8) we can subtract $\xi$ or $2\xi$ respectively, up to $o(1)$. To prove this, retain a second list of events alongside the generic list in the forced numerator. For each class $U$ of size $c$ with no internal $H$-pair choose every vertex $v\notin U$ having no pair to $U$ in $H\cup F$. The event that $U\cup\{v\}$ is independent is now specified by just its star of $c$ free edges; its probability is $(1+O(L^3/n))q^c$. There are $n-c-O(b(\Delta_H+\Delta_F))$ choices per retained class. Classes lost to holes or duplication between the two lists number at most $O(n^{9/20})$, so the claimed mean is obtained. Different retained classes yield different candidate events: a second size-$c$ class in the same $b$-set would have a forced internal pair from $v$ to $U$.

The additional joint-probability costs in the hazard bound are $o(1)$:
* A candidate in $D_0$ contains at most one point of each retained class, and a generic candidate at most two. For a fixed such candidate there are $O(b^2)$ adjacent retained stars, as the center and one leaf belong to the candidate. Thus their total cost is at most $O(m b^2 q^c)$ up to constant factors.
* Distinct centers have at most one common pair; a star has only $O(b)$ such neighbors. With the same center, distinct intersecting classes come from different partitions. A one-point intersection costs at most $O(n^2 q^{2c})$ in total (at most $n$ such cells, $n$ centers). For cells of size at least two the total is at most $O(n^{1+9/20}q^c)$, still $o(1)$.

For the complementary bound on the forced numerator for **one** partition, it suffices that the total product probability of nongeneric candidates through $F$ other than extensions of $c$-classes is $o(1)$, counting additionally all candidates with $h_T>0$ even if extensions. In fact hole-free extensions have total product probability at most $\xi+o(1)$, and the sum of their squared probabilities is $o(1)$. The conditional lower bound is then just Harris. We establish the required estimate in weighted placement mean next.

## 5. Placement with holes

For a uniform placement expand $2^h$ over subsets of internal holes. On admissible placements each marked edge occupies its own class and uses distinct endpoints. An ordered list of $r\le n^{2/5}$ such edges has placement probability at most $(2f)^r/(x)_{2r}$, so the sum is at most $(1+o(1))e^{\lambda_V}$. For the reverse bound use the same exponential series, equivalently draw $r$ Poisson with mean $\lambda_V\le n^{1/3+o(1)}$, choose holes independently uniformly from $H[V]$ and independently choose ordered internal slot pairs uniformly. With probability $1-o(1)$ the marked edges are disjoint, from different bases, and use distinct classes: the expected collision cost is bounded by
$$
 O\big(\lambda_V^2[(\Delta_H+b^2)/|H[V]|+b^2/f]\big)=o(1).
$$
Terms with zero denominator are omitted, and each hole has only boundedly many supporting bases. Also $r\le n^{.36}$ with high probability. In completing the random placement, an additional internal hole incident with a prescribed vertex or in a prescribed class costs at most
$O(r\Delta_H b/n+r|H|b^2/n^2)=o(1)$.
Two additional internal holes sharing a class cost $O(n\Delta_H^2 b^2/n^2+|H|^2 b^3/n^3)=o(1)$; two from the same base cost at most $O(|H| b^4/n^2)=o(1)$, and a new one using a marked base costs $O(rb^3/n)=o(1)$. The expected number of new internal holes is $n^{1/3+o(1)}$ or less, and the expected number of internal missing hull pairs is $o(1)$ (two prescribed points in the same class form an actual hole). This proves the normalization following (2).

For any fixed positions of the points of $T\cap V$, let $R$ count the internal pairs among these positions and $h_0$ the internal holes among them. The conditional expectation of $\mathbf1_{\rm adm}2^h$ is at most $(1+o(1))e^{\lambda_V}2^{h_0}$. Indeed the expansion on wholly unassigned pairs is bounded exactly as above, with the denominator shortened by $O(b)$ positions; the activities with one assigned endpoint sum to $O(b^2\Delta_H/n)=o(1)$. The falling-factorial corrections stay $1+o(1)$ up to the admissible cutoff. Since $|F[T]|=R-h_0$, for terms with $|F[T]|\ge1$ the factor $2^{h_0}2^{|F[T]|}$ is exactly $2^R$.

Here are the needed uniform placement estimates:
$$
 \mathbb E[2^R\mathbf1_{R\ge1}]\le n^{-1+o(1)},\qquad
 \mathbb E[2^R\mathbf1_{\{R\ge2,\,\text{no class contains }c
                           \text{ of the points}\}}]\le n^{-2+o(1)}. \tag{9}
$$
For clarity, bound by summing over disjoint groups of $i\ge2$ points actually sharing a class. Each group costs at most
$$
  A_i=\binom bi\left(\sum_{U\in\pi}(|U|)_i\right)
                      2^{\binom i2}/x^i ,
$$
with a single $1+o(1)$ correction for the denominator since at most $b$ points are placed. If applying upper bounds for the sum over classes one can use $x(c-1)_{i-1}$. Then $A_2\le n^{-1+o(1)}$, $A_3\le n^{-2+o(1)}$, $A_c\le n^{1+o(1)}/\mu_c(x)\le n^{-1.18+o(1)}$, $A_{c-1}\le n^{1+o(1)}/\mu_{c-1}(x)\le n^{-2.18+o(1)}$. Here $-A\log(.95)<.15$, with $A=2/\log2$ as in IV. The intervening terms are bounded by the endpoints using consecutive ratios $2^i(b-i)(c-i)/[(i+1)x]$, below one in the first two fifths, increasing across the middle fifth, and above one in the last two fifths for sufficiently large $n$. Summing the exponential series of groups proves (9), because two internal pairs require two groups or a group of size at least three.

For $h_T>0$ the first estimate in (9) multiplied by (5) gives $o(1)$ for the weighted mean of the nongeneric terms in question. For $h_T=0$ the second estimate multiplied by $m$ gives $o(1)$. Thus outside a set of weighted placement mass $o(1)$ their sum is $o(1)$ by Markov. This proves the complementary bound in §4 uniformly for the stated tilts.

## 6. Edge tilt and cancellation

Use $t_e=\theta\mathbf1_{e\subset V}$, or the sum of the two corresponding fields, also assigning this formal value to holes. For the free forced pairs $F$ the conditional log expectation of the weight times their absence indicator equals
$$
 \begin{split}
  |F|\log q &-p\sum_{e\in F}t_e+\frac{pq}2\sum_e t_e^2
          -p\sum_{e\in H}t_e+p\kappa\sum_e t_e\\
  &+\log\frac{\mathbb P_{\mathbf t}(D\mid F\text{ absent})}
                     {\mathbb P_{\mathbf t}(D)}+o(1).              \tag{10}
 \end{split}
$$
Indeed multiply the free-edge odds normalizers, apply (6), and impose the forced pairs in the tilted product law. Errors from the cubic term, the $O(t_e^2)$ forcing correction and adding back holes in the quadratic and $\kappa$ sums are $o(1)$ since $t_e=O(L/n)$, $|F|=O(nL)$ and $|H|\le n^{4/3+o(1)}$.

In the single formula the hole and $\kappa$ tilt terms combine to
$-p\theta(|H[V]|-\kappa N)=-\lambda_V+\kappa f$.
This cancels $-\kappa f$ from (8); $\kappa h=o(1)$. The free linear and quadratic terms give $-B/2+o(1)$. Including the extension cost from §4 gives (3), and scaling the field by $\ell$ gives the stated variant. In the two-term formula the cross terms are exactly those displayed in (4), up to $O(\theta(h+h'))=o(1)$; $\kappa g=o(1)$ in the sparse case since $g\le b n^{9/20}$. Without sparsity use only (8). This proves all assertions.

**Use in a second moment.** One can multiply each weight by $e^\xi$, a deterministic factor at the fixed profile. In the sparse-pair calculation this does not change the ratio; on other pairs it costs at most $O(L)$ in the log. For a truncation at $\log W_V\le n^{1/5}$ it suffices, by the $\ell=2$ bound, that $|\lambda_V-\kappa f|\le n^{1/6+o(1)}$, the uniform residue discrepancy used in HHKK §3. The proof of (2)–(4) itself did not need that discrepancy estimate.

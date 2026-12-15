# JSP-000960 — Full terminal adjacency for a subcritical visible type matrix

**Theorem (new, for independent review).** In the setting of colored terminal queries, let $r=\sum_{i=1}^s r_i$, with fixed $s$, $r_i/\sqrt{2n}\to a_i\in(0,\infty)$, and fixed symmetric zero-one matrix $K$ describing which color pairs are queried. If $\rho(K\operatorname{diag}(a))<1$, the **entire labelled visible adjacency**, given the true terminal host $G$, satisfies
$$
 d_{\rm TV}\!\left(\mathcal L(H_K\mid G),
      \mathcal L\big((X_e)_{\text{allowed }e}\mid
                            \text{no visible triangle}\big)\right)
   =o_{\mathbb P}(1),                                           \tag{1}
$$
where the $X_e$ before conditioning are independent $\mathrm{Ber}(D/(n-1))$ and $D$ is the actual mean degree of $G$. The samples are uniform ordered disjoint sets in the host, as before. For an empty mask (1) is trivial; assume otherwise. No comparison of the hidden color pairs or adaptive masks is made.

For example, in a uniformly sampled block of size $r\sim c\sqrt{2n}$ with fixed $0<c<2$, all visible **cross** edges of its equal split are asymptotically independent in total variation. Its branch mean is $c/2$, whereas the whole block has mean $c$. Thus this observation needs **no same-side latent edges**, even with a critical or strictly supercritical supporting block. In the early-time exact-time problem on the same geometry, repeated ties from the same hidden closure do require retention or an equivalent correlation mechanism. No claim is made for a visible matrix at or above criticality.

The proof recycles two audited mechanisms rather than a new probability model: the [graphic-forest Hellinger comparison](TERMINAL-MOVING-WINDOW-FULL-ADJACENCY-TV.md) and its host and one-color hole inputs. The new work is simultaneous density conservation for **different** color holes and the colored tree embedding estimate. Since visible components are logarithmic here, the latter uses only row and column degree control, not a new type-dependent spectral message estimate.

## 1. Conditional forest target and good sample

Work on deterministic good hosts as in 56c1a59d (1): $r,D\asymp\sqrt n$, maximum relative degree discrepancy $\eta\le n^{-c_0}$, maximum codegree $B+1\le r^\zeta$, relative degree variance $v\le r^{-1+\zeta}$, plus the nonprincipal spectral input of the cyclic proof. The slack $\zeta>0$ is arbitrarily small but fixed. Constants can depend on all fixed type parameters. Let $\sigma$ record the full labelled outside graph consisting of non-tree components of $H_K$, including their sample-position sets. For the independent comparison conditioned on this same $\sigma$, the remaining positions form a forest on the allowed graphic ground set. Exactly as in the uncolored proof its reference law is $Q_\sigma(F)\propto\theta^{|E(F)|}$, where $\theta=p_G/(1-p_G)$, $p_G=D/(n-1)$; the absent cross edges to $\sigma$ produce only a constant. Write $P_\sigma$ for the true conditional forest law.

The colored cyclic-bag theorem implies the TV match of the marginal laws of the entire $\sigma$. Indeed both have no complex components with high probability, and within each color the positions of any specified colored bag are chosen by the same uniform permutation kernel. It also gives probability $1-o(1)$ that at least $r_i/2$ forest positions remain for every color $i$: the cyclic mass is tight. We may discard failure of this observed event directly, before comparing conditional forests.

The BFS of the colored cyclic proof gives a deterministic $L=C\log n$ for which $\max|C_{H_K}|\le L$ outside probability $O(n^{-10})$, taking $C$ large. Here the upper inclusion construction can be given that rate: each host label is independently a multiple selection with probability $O(n^{-1})$, so the total overlaps are a sum of independent Bernoullis with $O(1)$ mean. It is less than any fixed constant times $\min_i r_i$ except with superpolynomially small probability; individual class surpluses have exponential tails. Combine this with the uniform rooted exploration tail. Furthermore the full sampled host degree is at most $\log^2n$ at every host vertex except with superpolynomially small probability, by its bounded-mean hypergeometric tail.

## 2. One true sample supplies all the common holes

Let $S_i$ be the actual selected host labels of color $i$, $S=\bigcup_i S_i$. For any omitted position set $J$, whose host labels are also denoted $J$, put
$$
 U_i(J)=V\setminus\left[(S\setminus J)
       \ \cup\ \bigcup_{j:K_{ij}=1}\ \bigcup_{x\in S_j\setminus J}N(x)\right].
$$
Positions of type $i$ inserted into $J$ must use distinct labels from their $U_i(J)$. For a deterministic choice of indices to omit, the union of its non-omitted blocking classes is a uniform subset of deterministic size. Thus its closed-neighborhood hole is exactly the single-color hole from 56c1a59d §2, with the size there replaced by that size. Then delete the selected labels of the remaining nonblocking classes; cardinality changes by $O(r)$ and every host row degree loses at most $\log^2n$ on the event above. In particular, with $m_i(J)=\sum_jK_{ij}|S_j\setminus J|$ and $h_i(J)=\exp(-Dm_i(J)/n)$, on one good event simultaneously for all $|J|\le 3L$,
$$
\begin{split}
 N_i(J):=|U_i(J)|&\ge c_1 n,\\
 |d_{U_i(J)}(x)-D h_i(J)|
     &\le C\!\left[D|g_x|+(A_G|g|)_x+
                \log^3n\sqrt{r(B+1)}+\log^2n+D/r\right]
                    \quad(x\notin S\setminus J).               \tag{2}
\end{split}
$$
The latter range is always outside the blocking sample. The one-color estimate used here is the conditional $x$ not in the blocking subset calculation (not conditional on its hole membership). The case of no blocking classes is deterministic apart from the $O(\log^2n)$ deleted neighbors. For uniformity there are only $\exp(O(\log^2n))$ deterministic omitted index sets and a fixed number of colors; the cited row failure bound is $\exp(-\Omega(\log^3n))$. The same size concentration for the baseline $J=\varnothing$ gives $|N_i(\varnothing)-nh_i(\varnothing)|/n=o(1)$ off superpolynomially small probability, using the one-vertex avoidance expectation and the $O(D)$ bounded difference. Therefore the failure cost here is superpolynomial. The omission sets later may depend on the actual observed graph.

For a fixed $J$ on this good event, abbreviate $U_i=U_i(J), N_i=|U_i|$, and for every allowed $i,j$ let $p_{ij}=\mathbf1_{U_i}^{\mathsf T}A_G\mathbf1_{U_j}/(N_iN_j)$. Double counting ensures $p_{ij}=p_{ji}$ even if the sets intersect and for $i=j$ (oriented degree convention). Define on $U_i$
$$
 f_{ij}(x)=d_{U_j}(x)/(p_{ij}N_j)-1.
$$
The uniform mean of $f_{ij}$ on $U_i$ is exactly zero. By (2), $\|f_{ij}\|_\infty\le n^{-c_2}$ for a fixed $c_2>0$ after polynomial slack, and $\mathbb E_{U_i} f_{ij}^2\le \bar v=O(r^{-1+2\zeta})$ for $n$ sufficiently large, since $\|A_G|g|\|_2\le\Delta\|g\|_2$ and $N_i\asymp n$. These bounds include both orientations; all denominators $p_{ij}N_j\asymp D$. No equality of the different hole densities is yet used.

## 3. Cross-hole density conservation

Set $p_0=D/n$, $C=A_G-p_0\mathbf1\mathbf1^{\mathsf T}$. For the full sample let $u_i=\mathbf1_{U_i(\varnothing)}$, $J_{ij}=u_i^{\mathsf T}C u_j$. We claim
$$
               \mathbb E\big[(J_{ij}/(nD))^2\big]=o(1/r),       \tag{3}
$$
uniformly over allowed pairs. This is the joint concentration of the ratio, not separate control of random degrees and sizes.

For distinct $x,y$, the event $x\in U_i(\varnothing),y\in U_j(\varnothing)$ asks each selected class $l$ to avoid the set
$$
 A_l=\{x,y\}\cup\bigl(N(x)\ {\rm if}\ K_{il}=1\bigr)
                    \cup\bigl(N(y)\ {\rm if}\ K_{jl}=1\bigr).
$$
These sets have cardinalities $K_{il}d_x+K_{jl}d_y+O(B+1)$. When drawing successive colors the no-hit probability for the new color $l$ is always bounded below by a positive constant, uniformly over previous allowed draws, from $r_l,|A_l|=O(r)$. With $Z_l$ the number of previously drawn labels in $A_l$, its log is
$$
 -r_l|A_l|/n +(r_l/n)Z_l+O(1/r);
$$
the Taylor error for the product is uniform, including $O(r)$ earlier draws. On earlier exclusions $\mathbb E Z_l=O(1)$, because it is $O(1)$ unconditionally and those earlier exclusions have probability bounded below. Since $r_l Z_l/n$ is bounded, $e^{(r_l/n)Z_l}-1\le C (r_l/n)Z_l$. Iterating conditional avoidance gives
$$
 \mathbb E[u_i(x)u_j(y)]
  =a_i(x)a_j(y)(1+O((B+1)/r)),\qquad
  a_i(x)=e^{-m_i(\varnothing)d_x/n}.
$$
Now $a_i=h_i(\varnothing)(\mathbf1+b_i)$ with $|b_i(x)|\le C|g_x|$, $C\mathbf1=Dg$, $\mathbf1^{\mathsf T}C\mathbf1=0$, $\|C\|\le CD$, and $\sum_{xy}|C_{xy}|\le 2nD$. Diagonal $x=y$ has absolute matrix entry $p_0$ and is negligible. Inserting the expectation yields $|\mathbb E J_{ij}|/(nD)=O(v+(B+1)/r)$.

For variance use the permutation slice argument in 50107dcd §2, now on all ordered color slots. Reveal the positions successively; couple two choices for the next unrevealed position by transposing the two host labels among all unrevealed positions. The resulting two samples are individually uniform after averaging, and their label sets can differ either by a replacement or just by a swap of two selected labels' colors. In either case $u_i'-u_i$ has support $O(D)$ and at most two of these coordinates are in $S\cup S'$, since labels selected in both samples are always excluded. From (2) and the baseline size estimate, off a superpolynomial failure $\|(Cu_i)_x\|\le D\,\epsilon_n$ for all $x\notin S$, all $i$, for a deterministic $\epsilon_n=o(1)$; the bound $O(D)$ holds always. Thus
$$
 u_i'{}^{\mathsf T}C u_j'-u_i^{\mathsf T}C u_j
   =(u_i'-u_i)^{\mathsf T}C u_j+u_i'{}^{\mathsf T}C(u_j'-u_j)
$$
has absolute value $O(D^2\epsilon_n+D)$ on both good samples and $O(D^2)$ always. Jensen on the conditional mean differences then bounds the variance by $O(r[D^4\epsilon_n^2+D^2])+o(1)$ (sum over $r$ position exposures). Dividing by $(nD)^2$ and adding the squared mean proves (3).

For any allowed pair in any omitted set $|J|\le3L$, enlarged hole indicators change on $O(LD)$ coordinates. The last difference identity and the uniform row bound $O(D)$ for $C\mathbf1_W$ for any $W\subseteq V$ give
$$
 \left|\,p_{ij}(J)/p_0-1\,\right|
      \le C\bigl(|J_{ij}|/(nD)+L/r\bigr)                       \tag{4}
$$
on the good sample, using both $N_i(J),N_j(J)\ge c_1n$. Equation (3) is for the same full actual sample in all these changes.

## 4. Counts of small colored forests in the same holes

Let $F_0$ be any labelled colored forest of $k\le 3L$ positions, with edges all allowed. The number of injective assignments into the holes that preserve all its edges and rule out its other **allowed** pairs is
$$
 \left(\prod_i N_i^{k_i}\right)
 \left(\prod_{xy\in E(F_0)}p_{i_x i_y}\right)
 \bigl[1+O(\log^C n\,r^{-1+2\zeta})\bigr].                    \tag{5}
$$
To prove this first count unrestricted homomorphisms, allowing repeated labels. For an oriented type pair $i,j$ define
$$
 (T_{ij}h)(x)=(p_{ij}N_j)^{-1}\sum_{y\in U_j}A_G(x,y)h(y).
$$
Its row sum is $1+f_{ij}(x)$, and its adjoint for uniform measures on the two sets is $T_{ji}$. Schur's inequality gives norm $\le1+\bar\eta$ on these $L^2$ spaces, $\bar\eta=\max\|f_{ij}\|_\infty$. Root each tree, and define its normalized descendant functions $H_x=\prod_{u\text{ child}}T_{i_x i_u}H_u$ from $H=1$ at the leaves. The ratio for a single tree is the uniform mean of its $H_{\rm root}$; ratios multiply across trees. By near-one row sums, each $H_x$ lies between $(1-\bar\eta)^{k_x-1}$ and $(1+\bar\eta)^{k_x-1}$, $k_x$ its subtree size. Telescoping products and the norm bound also give $\|H_x-1\|_2\le Ck_x\sqrt{\bar v}$: more explicitly at each depth the multiplicative loss in this recursion is $\le1+Ck\bar\eta$, so the combined amplification over depth at most $k$ is $1+o(1)$. In taking means of one child's message, adjointness and $\mathbb E_{U_j} f_{ji}=0$ yield
$$
 \mathbb E_{U_i}T_{ij}H_u-1
   =\mathbb E_{U_j}(H_u-1)+
       \mathbb E_{U_j}[f_{ji}(H_u-1)].
$$
The last term is $O(k_u\bar v)$. In averaging the product over children, the difference from the sum of its linear terms is $O(k_x^2\bar v)$ by Cauchy–Schwarz: the sum of the sup-norm deviations is $O(k_x\bar\eta)=o(1)$, and that of their $L^2$ norms is $O(k_x\sqrt{\bar v})$. Thus the mean difference at the root is $O(k^3\bar v)$, also after multiplying across trees. This proves the first approximation without a color-specific mixing hypothesis.

Under the uniform homomorphism law each new tree-root label has probability at most $C/n$ per label, and each new child given its parent has probability at most $C/D$ per allowed host neighbor, by these same uniformly near-one descendant functions. This follows by integrating the unexposed child subtrees in any parent-first order. For any collision request this gives probability $O(1/D)$, whether the possible images overlap across colors or not. For a visible unrequired adjacency with the earlier endpoint already exposed, if the later endpoint is a child then its required parent is a distinct earlier position. Exclude prior collisions before charging the adjacency, so its parent and the earlier endpoint map to distinct labels; there are at most $B$ common-neighbor options. For a new root, at most $\Delta$ labels are adjacent to the earlier endpoint, giving $O(D/n)$. Thus the lost fraction after excluding collisions and all unrequired visible pairs is $O(k^2(B+1)/D)$. No constraint is imposed on the other pairs. These estimates prove (5).

## 5. Completing the visible forest law

The proof of [50107dcd §§3–5](TERMINAL-MOVING-WINDOW-FULL-ADJACENCY-TV.md) applies to the graphic matroid on the **allowed** pair set: its generating weights are still $\theta^{|E(F)|}$. For the remaining positions with at least $r_i/2$ of each color, its ground-set cardinality $m\asymp r^2$. The same independent-set polarization with $m$ dummy elements has gap at least $1/m$; this is about the allowed graph, not the unrestricted graphic matroid or its complement. The projected move weights times $m$ are bounded by 1 for a deletion, $\theta$ for an addition and $\theta/(m-|E(F)|+1)$ for an exchange with specified changed edges. Total scaled weight is $O(r)$.

For one move take $J$ to be the union of the components incident to a changed edge, symmetric in $F,F'$; at most three original forest components are involved and there are no observed edges from them to the exterior in either state. On the actual size-good source, $|J|\le3L$. For the same exterior assignment of host labels outside $J$, the two true weights are proportional to counts (5) in the exact same holes $U_i(J)$; on the good sample both counts are positive. At most two pair-density factors can differ. In their ratio the identical color-size factor cancels. Divide by the reference move's exact odds $\theta^{|E(F')|-|E(F)|}$; since $\theta/p_0=1+O(1/r)$, (4) and (5) bound the log discrepancy by
$$
 C\Bigl(\log^C n\,r^{-1+2\zeta}+
           \max_{i,j}|J_{ij}|/(nD)+L/r\Bigr)                  \tag{6}
$$
when the relative errors are small, and by the clipped bound 1 otherwise for squared Hellinger cost. This does not require cancellation between the densities of *different* color pairs in an exchange.

For completeness, the conditional density $\sqrt{P_\sigma/Q_\sigma}$ has variance under $Q_\sigma$ controlling squared TV. Apply the above chain Poincaré and lift to shared exterior assignments in each pair of neighboring states by the reverse triangle inequality for Euclidean norms. The difference of square roots of the two lifted densities is bounded in square by their sum times the clipped squared log difference. Reversibility makes the two contributions equal on interchanging the states, leaving only an expectation over actual sources and their true exterior assignments. Different moves use different exterior index sets of the same actual sampled injection, not a common distribution for selected host labels under the two states. A bad source can be charged $O(r)$ times its failure probability, negligible by §§1–2. On good sources, use (3) and (6) with total move weight $O(r)$; the average squared TV cost is
$$
 O\!\left(r\log^C n\,r^{-2+4\zeta} + r\,o(1/r)+ L^2/r\right)=o(1)
$$
for sufficiently small $\zeta$. Thus conditional forest law replacement succeeds in average TV. Combine with the $\sigma$ marginal replacement and the discarded observed mass event from §1 to obtain (1).

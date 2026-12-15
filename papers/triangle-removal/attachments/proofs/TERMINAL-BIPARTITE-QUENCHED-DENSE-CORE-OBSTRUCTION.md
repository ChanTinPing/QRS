# JSP-000960 — A quenched support obstruction for independent bipartite masks

**New result for independent review.** Let $r\sim c\sqrt{2n}$ vertices be sampled on **each** side of a deterministic balanced bipartite query mask; reveal every cross-edge and no same-side edge. Let $G_*$ be the genuine terminal host and $p_G=D/(n-1)$ its actual edge density. Define
$$
 \begin{split}
 g(a)&=a-4+e^{-a}(a^2+3a+4),\\
 a_*&=\text{the unique strictly positive zero of }g,\\
 c_*&=\frac{a_*}{1-e^{-a_*}(1+a_*)}\ \approx\ 3.588047.
 \end{split}                                                     \tag{1}
$$
Then for every fixed $c>c_*$,
$$
 d_{\rm TV}\!\left(
     \mathcal L(X_{A,B}\mid G_*),\ G_{r,r}(p_G)\right)
                              \xrightarrow{\mathbb P}1.       \tag{2}
$$
This uses $p_G r\to c$; the supporting block has $2r$ vertices, while $c$ is the mean degree of the **visible** independent bipartite model. The support-counting estimate itself is uniform for **any** deterministic host on $n$ vertices, provided the reference probability satisfies $rp\to c>c_*$. This is a quenched statement: its separating support depends on the realized host. It does not imply the corresponding unconditional or host-free TV lower bound. The host-free wedge distinction at scale $n^{2/3}$ per side is separate.

We do not invoke a bipartite giant-3-core theorem, prove sharpness of (1), or assert anything at equality. A **fixed** number of parallel peeling rounds already supplies the needed linear excess. This avoids exchanging the local-limit and infinite-peeling limits.

## 1. Counting compatible dense graphs on an arbitrary fixed host

Fix a deterministic host $G$ on $[n]$, an ordered pair of classes of $r$ positions, and denote by $\mathcal S_G$ the set of all $r$-by-$r$ labeled visible bipartite adjacencies of disjoint host injections. Conditional on this $G$, actual graph samples have probability one of lying in $\mathcal S_G$. For $H\sim G_{r,r}(p)$, $rp\to c>0$, suppose independently of the host that with probability tending to one there exist $I,J\subseteq[r]$ such that
$$
             e_H(I,J)-2(|I|+|J|)\ge\eta r                    \tag{3}
$$
for a constant $\eta>0$. Let $v=|I|+|J|$. If $H\in\mathcal S_G$ and (3) holds, the **exact** matrix on $(I,J)$ must match some host injection on these selected positions. There are at most $n^v$ restrictions of full injections, each determining a specific cross pattern. If that pattern has $e\ge2v+\eta r$, its independent probability is $p^e(1-p)^{|I||J|-e}\le p^{2v+\eta r}$. Thus uniformly in the host
$$
 \Pr[H\in\mathcal S_G,\ (3)\text{ for some }I,J]
 \le 2^{2r}\max_{v\le2r}(n p^2)^v\,p^{\eta r}
 =\exp(-\eta r\log r+O(r)).
                                                               \tag{4}
$$
The last step uses $np^2=O(1)$; the choice of positions costs only $2^{2r}$ because the host injection determines **all** their edges and nonedges, not just a certificate of edges. By (3)–(4), $G_{r,r}(p)(\mathcal S_G)=o(1)$ uniformly. The whole-block count alone yields this conclusion for $c>4$, since $e_H([r],[r])=(c+o_{\mathbb P}(1))r$. Finite peeling supplies (3) earlier.

## 2. Fixed-round colored peeling, derived directly

On the genuine bipartite **reference** $H\sim G_{r,r}(p)$, start with all vertices and in each round simultaneously delete vertices with current degree at most two. Let $V_t$ and $E_t$ denote the total vertices and edges after $t$ rounds; what remains is a visible induced submatrix. Define
$$
 x_0=1,\qquad x_{t+1}=\Pr(\operatorname{Pois}(c x_t)\ge2),
 \qquad u_t=\Pr(\operatorname{Pois}(c x_{t-1})\ge3)
 \quad (t\ge1).                                                  \tag{5}
$$
For each **fixed** $t$,
$$
                         V_t/r\ \xrightarrow{\mathbb P}\ 2u_t,
      \qquad             E_t/r\ \xrightarrow{\mathbb P}\ c x_t^2 .
                                                               \tag{6}
$$

Here is a finite-depth proof. A bounded-depth exploration from one or two specified vertices, or from the endpoints of one or two disjoint specified cross edges conditioned present, converges to independent alternating-color Poisson($c$) Galton–Watson branches (keep only the prescribed edge or edges as connections between the corresponding roots). Expose each neighborhood up to the desired fixed depth, explicitly treating a prescribed edge as already known. The expected explored size is bounded by a constant depending on depth and $c$, by the $r$-slot binomial upper branching comparison. Thus one can first cap at a fixed $M$ total nodes, losing $O(1/M)$ for the fixed depth. On the cap, unintended meetings of branches and extra non-tree edges have probability $O(M^2p)=o(1)$: only $O(M^2)$ cross pairs between already exposed labels could supply such a meeting or an extra link, in addition to the prescribed edges. These bits can be checked when both labels become known or when a root is first joined, and previously decided bits do not count as new events. On the collision-free exploration, each next fresh batch uses $\operatorname{Bin}(r-O(M),p)$, uniformly converging to $\operatorname{Pois}(c)$ on the finitely many steps of the cap. Let $r\to\infty$ then $M\to\infty$. This proves the claimed one- and two-root local convergence in the actual bipartite reference. No all-round core result on the uncolored model is being transferred.

For the tree calculation, an oriented branch message at horizon $h$ says its endpoint survives $h$ rounds with the other endpoint held present. At round zero all messages are one, and in round $h+1$ a message is one exactly when at least two other incident branches send positive messages of horizon $h$. A root without a forced neighbor needs three. This recursion is exact for the locally tree-like finite neighborhoods. One way to verify necessity and sufficiency is to keep the parent present temporarily: if the focal endpoint survives without that help beyond the actual edge, the forced-parent version also survives. In the other direction the three positive root-supporting branches at horizon $h$ also support all earlier rounds by monotonicity, so the root remains present throughout and each forced-branch calculation was valid. For a planted edge, both directed messages at horizon $t$ must be positive for both endpoints to survive; when both are positive their supporting branches and the planted edge witness simultaneous mutual survival at each earlier round. Thus the one-root probability is $u_t$, and the planted-edge survival probability is $x_t^2$ by independence of its two outside branches. This is the usual finite-round message recursion; for context on its use in core proofs see [Coja-Oghlan et al., *Warning Propagation: stability and subcriticality*](https://arxiv.org/abs/2111.15577). The calculation here needs only fixed depths on the two-color graph.

For concentration of $V_t$, the covariance between two distinct fixed vertex indicators tends to zero by the same two-root argument, uniformly for the finitely many color patterns, so $\operatorname{Var}(V_t)=o(r^2)$. For $E_t$, an edge indicator requires the cross pair first be present; thus its expectation is $p(x_t^2+o(1))$. For two disjoint cross pairs its covariance with the other indicator is $p^2 o(1)$ by the planted-two-edge local convergence, uniform by label exchangeability. Pairs of distinct cross edges sharing an endpoint number $O(r^3)$; their covariance is bounded in absolute value by $O(p^2)$ regardless of the detail of pruning. Individual edge diagonal variances total $O(r^2p)=O(r)$. Hence $\operatorname{Var}(E_t)=o(r^2)$, proving (6).

## 3. A fixed-round positive excess whenever $c>c_*$

Let $F(a)=1-e^{-a}(1+a)$ and $U(a)=1-e^{-a}(1+a+a^2/2)$. Iterating (5) from one decreases to the largest fixed point $x$ of $x=F(cx)$, since the scalar map is continuous and monotone. For a nonzero fixed point set $a=cx$, so $c=a/F(a)$. The limiting excess per side length is
$$
                      c x^2-4U(a)=a F(a)-4U(a)=g(a).
$$
To verify (1) and the branch choice, $g'(a)=1-e^{-a}(1+a+a^2)$. The function $e^a-1-a-a^2$ has exactly one positive zero: its second derivative changes sign once from negative to positive, its derivative starts at zero, and it eventually tends to $+\infty$, so the function itself decreases then increases. Thus $g$ decreases and then increases on $(0,\infty)$, with $g(0)=0$ and $g(a)\to+\infty$. This gives exactly one positive zero $a_*$. The derivative of $a/F(a)$ is $g'(a)/F(a)^2$, strictly positive on the branch starting at $a_*$. For $c>c_*$ that branch supplies a fixed point with $g(a)>0$; the iteration from one selects its largest fixed point, hence a value on that same positive-excess branch. Choose **one finite** $t=t(c)$ large enough for $c x_t^2-4u_t>2\eta$ with some fixed $\eta>0$. Equation (6) then yields $E_t-2V_t\ge\eta r$ with probability tending to one, establishing (3).

If instead one deletes only degree-zero and degree-one vertices, the analogous 2-core criterion replaces $F(a)$ by $1-e^{-a}$ and $U(a)$ by $1-e^{-a}(1+a)$, giving a larger cutoff (about $3.695$). The three-core finite-round criterion is stronger because every deletion of a vertex of degree at most two weakly increases $E-2V$. This is a sufficient upper separator for the conditional model, not an identification of the onset of failure. Averaging (4) after taking conditional TV would still be a quenched-distance statement; it cannot move the host-specific support event outside the conditioning.

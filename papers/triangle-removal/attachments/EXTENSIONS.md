# Further triangle-removal results

[Paper](../triangle-removal.pdf) · [Supplementary proofs](proofs/README.md)

These extensions and diagnostic examples are separate from the main theorem statements and their Lean replay.

## Appendix note: restricting the triangle-conditioned comparison

Fix a common density $q$, let $Q_j$ denote $G(j,q)$ conditioned triangle-free, and restrict from $K$ positions to the first $k\le K$. Uniformly for $Kq\le L$, where $L$ is fixed, this restriction changes the reference law by only $O_L(K^{-1/2})$ in TV.

To see this, let $A_j$ be the triangle-free event on the first $j$ positions of the unconditioned graph, and let $X$ be the independent internal edge bits on the first $k$. Let $g(X)$ be the conditional probability that there are no triangles touching an outside position. Flipping an internal edge changes $g$ by at most $(K-k)q^2$: a triangle affected by that flip must use one outside position and two independent cross-edges. Therefore Efron–Stein gives
$$
\operatorname{Var}(g)\le \binom{k}{2}q(1-q)(K-k)^2q^4 .
$$
The projected reference has density $g/\mathbb E[g\mid A_k]$ against $Q_k$. Since $\operatorname{Var}(g\mid A_k)\le\operatorname{Var}(g)/\Pr(A_k)$, its TV distance to $Q_k$ is at most $\sqrt{\operatorname{Var}(g)}/[2\Pr(A_K)]$. Harris gives $\Pr(A_K)\ge(1-q^3)^{\binom K3}$, bounded away from zero in this regime.

Given one host, the true uniform sample restricts exactly. Consequently, if $\delta(j)$ denotes its $j$-position TV distance to $Q_j$, then $\delta(k)\le\delta(K)+O_L(K^{-1/2})$. At bounded multipliers, successful fits transfer downwards and asymptotic lower bounds transfer upwards without loss. This orders the comparison without establishing convergence or a sharp threshold.

The same estimate holds for any deterministic mask on the $K$ positions, where the smaller reference is iid queried edges conditioned only on fully visible triangles. Now $X$ consists of the visible bits and $g$ is the conditional probability of no other triangles. Flipping a visible edge changes $g$ by at most $Kq^2+qS$, where $S$ counts the present visible companions in triangles having one hidden edge. Those companion bits are distinct, and there are at most $2K$ of them, so $\mathbb E S^2=O_L(1)$. The resampling bound is then $O_L(K^2q\,K^{-2})=O_L(K^{-1})$ for $\operatorname{Var}(g)$, giving the same TV estimate. This extends the static reference calculation to masks, not the true-host full-block theorem or adaptive queries.

For a balanced cross-edge mask at its own critical point, $Kq\to2$, one centered statistic separates the finer behavior of three laws. Sum $(X_e-q)(X_f-q)$ over pairs of visible edges sharing a vertex. Calibrate all three laws to the same visible edge mean $q$. This sum has limiting quenched means $-2/3$ for sampling from the actual host, $0$ for iid cross edges, and $-1$ for the cross projection of a direct $K$-label triangle-conditioned reference. The scale of fluctuations is at most order $\sqrt K$ in fixed moments; bounded truncations therefore give only vanishing TV lower bounds, of order at least $K^{-1/2-\varepsilon}$ for every fixed $\varepsilon>0$, against each reference. This is compatible with $o(1)$ TV to iid cross edges. Detailed comparison.

### The static cross mask has a separate wedge scale

For the **static reference alone**, the law of cross edges in triangle-conditioned $G(K,q)$ is within $o(1)$ TV of the iid cross law reweighted by $e^{-qW}$, where $W$ counts visible wedges, whenever $K^2q^3\log^2K=o(1)$. The penalty is the price of forbidding unqueried closing edges. A homogeneous density adjustment removes its linear edge-count term, but not the centered wedge term. If the two sides have limiting fractions $\rho,1-\rho$, and $K^3q^4\to\lambda<\infty$, the optimal TV over **all** homogeneous iid rates tends to $2\Phi(\sigma/2)-1$, where $\Phi$ is the standard normal cdf and $\sigma^2=\rho(1-\rho)\lambda/2$. It tends to one if $K^3q^4\to\infty$ within the same wedge-approximation range. Thus at $q\asymp n^{-1/2}$ the static density-only comparison has its own $K\asymp n^{2/3}$ transition. This does not extend the approximation of the actual host to that scale. 

### Why a visible-triangle veto can fail for adaptive queries

First query all edges incident to one position. If it is isolated, expose every remaining edge; otherwise stop. Let $a_K=(1-q)^{K-1}$ and let $b_j$ be the probability that $G(j,q)$ is triangle-free. If we condition the full reference before running the policy, the isolation branch has probability $a_Kb_{K-1}/b_K$. If we instead run the policy on iid edges and discard only transcripts that reveal a triangle, the same branch has probability $a_Kb_{K-1}/(1-a_K+a_Kb_{K-1})$. The short branch never reveals a triangle, regardless of what its unqueried edges contain.

For $Kq\to c>0$, the two branch probabilities tend to $a$ and $ab/(1-a+ab)$ with $a=e^{-c}$, $b=e^{-c^3/6}$. At $c=1$ the gap is about $0.03784$, giving a TV lower bound. The critical full-sample theorem transfers this lower bound to the corresponding transcript from the actual host, since applying the same adaptive policy can only decrease TV to the **correct** reference. The general correction on a transcript with no visible triangle is to weight it by the conditional probability that its unseen completion has no triangle, then normalize. This counterexample concerns dropping that weight, not applying an adaptive policy to a correctly conditioned reference.

### A small adaptive query budget can ignore the veto altogether

Let $X\sim G(K,q)$, $W$ be its triangle count, and $\mu=\binom K3q^3$. An adaptive policy queries individual pairs, possibly with an independent random seed. Let $T$ be its transcript and let $m$ be the expected number of distinct queried pairs under $X$. For $K\ge3$, $0<q<1$,
$$
d_{\rm TV}\big(\mathcal L(T\mid W=0),\mathcal L(T)\big)
\le \frac{\mu}{\Pr(W=0)}
   \left[\frac{3m}{\binom K2}+q^3+3(K-3)q^2\right].
$$
In particular, the bound is $O_L(m/K^2+1/K)$ for $Kq\le L$ with $L$ fixed, by Harris. A worst-case bound of $o(K^2)$ queries is sufficient. This does not count a whole-neighborhood query as one pair query.

For the proof, choose an independent uniform triple and plant its three edges, obtaining $X^+$ with count $W^+$. The planting identity is $\mathbb E[WF(X)]=\mu\mathbb E[F(X^+)]$, also with the independent policy seed inside $F$. Using the same seed, the transcript cannot change unless the original run touches one of the three planted edges. The probability of this is at most $3m/\binom K2$. The expected absolute difference between $W^+$ and $W+1$ is at most $q^3+3(K-3)q^2$: the planted triangle may have been present already, and any other new triangle uses one forced edge and two original edges.

For a transcript event, let $S$ be its centered indicator. Solve $\mu f(j+1)-jf(j)=\mathbf1_{\{j=0\}}-e^{-\mu}$ by taking $f(0)=f(1)$ and $f(j)=e^{-\mu}(j-1)!\mu^{-j}\sum_{i\ge j}\mu^i/i!$ for $j\ge1$; thus $0\le f(j)\le1$. Multiplying by $S$ and using the planting identity writes $\mathbb E[S\mathbf1_{\{W=0\}}]$ as $\mu\mathbb E[S(X)f(W+1)-S(X^+)f(W^+)]$. Split at $S(X)f(W^+)$ and use the two coupling bounds. Taking the supremum over transcript events gives the claim.

At sizes covered by the true full-sample comparison, the same adaptive policy on the actual induced sample is therefore close to iid answers at its observed density $q$, provided it queries a vanishing fraction of pairs and uses no other information about the realized host. This is a transcript statement; the whole adjacency law still needs conditioning. The preceding counterexample reads a positive fraction of all pairs on a branch of positive limiting probability.

### The triangle veto is invisible to the complete packet of growing components

Let $A_L$ retain every labelled component of size at least $L$, including all its vertices and edges. For $X\sim G(K,q)$ in $|Kq-1|\le b K^{-1/3}$, $L\ge3$, the triangle count $W$ and $A_L$ are within $O_b(L^{-1/2}+K^{-1/3})$ in joint TV of an independent $\operatorname{Pois}(\binom K3 q^3)$ and the unconditional $A_L$. Accordingly, the packet law with and without the veto has the same error order. In particular, this applies at $L=\lceil\delta K^{2/3}\rceil$ with error $O_{b,\delta}(K^{-1/3})$ for the reference comparison.

Plant an independent uniform triangle as above. The packet cannot change if each of the three hit components has size less than $L/3$, so its change probability is at most $3\Pr(|C(v)|\ge L/3)$ for a uniform vertex $v$. The size of its component is dominated by the total progeny of a Poisson Galton–Watson process with mean $\Lambda=-K\log(1-q)=1+O_b(K^{-1/3})$. Indeed the breadth-first queue can be padded to $K$ Bernoulli trials per processed position, even as the unseen set shrinks. The finite total-progeny mass at $j$ is $e^{-\Lambda j}(\Lambda j)^{j-1}/j!\le Cj^{-3/2}$; the probability of infinite progeny is at most $2(\Lambda-1)_+$, by the extinction equation. This bounds the planting error by $O_b(L^{-1/2}+K^{-1/3})$.

For a joint test $h(w,A)\in[0,1]$, solve the Poisson Stein equation for each fixed $A$ with right side $h(j,A)-\mathbb E[h(P,A)]$, where $P$ has the indicated Poisson law. Its tail-sum solution satisfies $|f_A(j)|\le e^\mu/j$ for $j\ge1$, where $\mu=\mathbb EW$. The planting identity turns the expected Stein difference into $\mu\mathbb E[f_{A_L}(W+1)-f_{A_L^+}(W^+)]$. Changing the packet costs at most twice the uniform solution bound times its change probability; changing the count costs at most that same bound times $\mathbb E|W^+-W-1|=O(K^{-1})$. This gives joint TV as stated. Conditioning on $W=0$ costs at most twice the joint error divided by $\Pr(W=0)$, which stays bounded below.

The condition $L\to\infty$ is also necessary. If $L\le L_0$ on a subsequence, fix $s=\max(3,L_0)$ and take a triangle with a path attached, on $s$ vertices. In the unconditioned critical graph the count of components isomorphic to this graph has mean tending to $a=e^{-s}/|\mathrm{Aut}(H)|>0$ and second factorial moment tending to $a^2$ (distinct occurrences are disjoint, and the between-component absent edges only change the asymptotics by $1+o(1)$). Its probability of occurring is thus bounded away from zero. It is visible in the retained packet, whereas under the veto it is impossible.

Projecting the checked critical true-sample comparison onto $A_L$ gives the corresponding quenched comparison to **plain** $G(K,q)$ for $L\to\infty$, at the observed terminal density and with the same sample-label convention. Bounded $L$ cannot work even for the true packet, which is triangle-free. The displayed rate concerns removal of the ER veto, not the error of the true-process comparison. This is an observable of the full sampled adjacency, independent of the preceding pair-query budget condition.

## Appendix A. Additional component and time-dependent observables

See the critical and supercritical sampling section, the [lattice longest-chain theorem](proofs/TERMINAL-SUPERCRITICAL-KERNEL-CHAIN-EXTREMES.md) with its [direct-reference check](proofs/TERMINAL-SUPERCRITICAL-KERNEL-CHAIN-EXTREMES.md), and the [extreme nongiant tree packet](proofs/TERMINAL-SUPERCRITICAL-SECOND-COMPONENT-EXTREMES.md). The two extreme packets also agree **jointly**: the longest chains in the giant kernel and the largest trees outside the giant have asymptotically independent Poisson descriptions in their separate integer windows. Conditioning on finitely many isolated trees leaves an exact smaller site sample in a host with a small deleted neighborhood, so the chain comparison survives that conditioning. [Joint extreme packets](proofs/TERMINAL-SUPERCRITICAL-JOINT-EXTREME-PACKETS.md).

Two further examples make the scopes concrete. Along the common ordering, an early point's entrances into the giant, core and kernel are the first three arrivals of one Poisson process with cumulative intensity $\lambda y(\lambda)$, where $y=1-e^{-\lambda y}$. On the other hand, at fixed sufficiently large $\lambda$, the entire length-marked kernel is distinguishable from the direct reference if the realized terminal host is supplied to the test. Neither fact identifies the joint pairing of the kernel when the host is hidden. [Entrance clocks](proofs/TERMINAL-SUPERCRITICAL-GIANT-CORE-ENTRY-CLOCKS.md) · [Known-host separation](proofs/TERMINAL-SUPERCRITICAL-KERNEL-QUENCHED-SUPPORT-SEPARATION.md).

## Appendix note: a six-edge diagnostic for the next model

Let $T_{2,3}(G;q)$ sum, over all $N_{2,3}=\binom n2\binom{n-2}{3}$ copies of $K_{2,3}$ on the named vertices, the product of $A_e-q$ on its six edges. With $q$ the actual edge density of the deletion leave,
$$
 \frac{T_{2,3}(G_*;q)}{N_{2,3}q^7}\xrightarrow{\mathbb P}-\frac65 .
$$
This signed statistic is not the ordinary count of copies. Each copy queries three potential common neighbors of the same pair of vertices; the correction arises because all three queries can depend on the same unqueried edge of that pair. The proof isolates this internal term and shows that the remaining conditional-mean and centering terms are smaller at the scale in the display. [Six-edge calculation](proofs/NATURAL-K23-TRUE-OFF-CLOSURE.md). This supplies a quantitative target for a model adjusted to match the four-cycle statistic, not a proof that such an adjusted model fails.

## Appendix note: a positive four-cycle reward can condense

On the unrestricted triangle-free exact-$m$ fiber with inherited degree parity, consider a density proportional to $\exp(\beta_n T_q/\sqrt n)$, with $q=m/\binom n2$ and $T_q$ the signed statistic in Section 2. If $\beta_n>0$ and $n\beta_n/\log n\to\infty$, then for $m$ of order $n^{3/2}$ this measure typically has maximum degree at least $c n^{3/4}$. The true leave instead has maximum degree of order $\sqrt n$. Consequently the tilted model is asymptotically separated in total variation, also for mixtures over the exact edge count.

The mechanism is a dense complete bipartite graph on order $n^{3/4}$ vertices. The rest of the graph can be filled to match the edge count and degree parity exactly. Its signed four-cycle reward is order $n^3$; the logarithm of the number of graphs in the whole fiber is at most order $n^{3/2}\log n$. At this field scale the reward overrides that entropy. This does not rule out a model with a hard degree restriction or a different potential. [Condensation argument](proofs/TERMINAL-POSITIVE-C4-SOFT-CONDENSATION.md).

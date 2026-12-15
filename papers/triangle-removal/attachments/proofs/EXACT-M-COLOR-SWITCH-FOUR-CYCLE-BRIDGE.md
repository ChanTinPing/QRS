# A centered-four-cycle benchmark for arbitrary exact-count mixtures

**New reduction, for independent audit.** Let $P_n$ be the true triangle-removal leave law, and $Q_n=\sum_m r_n(m)U_m$ any mixture of uniform parity-compatible triangle-free exact-size fibers. Put $p=M/\binom n2$, $A_{xy}$ for graph adjacency, and
$$
       \mathcal T_p=\sum_{F\cong C_4}\prod_{xy\in E(F)}(A_{xy}-p),
       \qquad N_4=3\binom n4,\qquad b=1/\sqrt2.
$$
We prove the implication
$$
  d_{\rm TV}(P_n,Q_n)\longrightarrow0
      \quad\Longrightarrow\quad
  \frac{\mathcal T_p}{N_4p^5}\overset{P_n}{\longrightarrow}2.               \tag{61}
$$
Every step also holds along a subsequence on which the premise holds. In particular a non-$2$ dynamic limit (or any fixed-probability departure from $2$) would now separate the count-matched model without a canonical count-atom estimate. This note does **not** prove such a true departure. The static benchmark is also known in the ordinary calibrated candidate at its own drawn count; (61) is an implication for arbitrary mixing weights.

The argument uses the two-root conditional recoloring rule, but here takes **all** XOR components. The novel step for the component tail uses a sparse exact-size reservoir on the **exterior** while leaving both root rows unobserved. It does not treat the adaptive union of two neighborhoods as an independent vertex sample.

## 1. A deterministic full-color identity

Take the sum over unordered root pairs $u,v$, and unordered outside tip pairs $x,y$, of
$$
 (A_{ux}-A_{vx})(A_{uy}-A_{vy})
       \big[c_{G-\{u,v\}}(x,y)-(n-4)p^2\big].
$$
Call this sum $B_{\rm all}$, and split it as $B_{\rm in}+B_{\rm cross}$ according as the tips lie in the same or different components of the exterior XOR graph $G[S_{uv}]$; terms involving tips outside $S_{uv}$ vanish. Let $W=\sum_x\binom{d_x}2$, $D_2=\binom M2-W$ be the number of unordered disjoint edge pairs, and $P_j$ the number of unoriented simple $j$-edge paths. Exact multiplicities give
$$
     B_{\rm all}=4(n-4)C_4-P_4-(n-4)p^2\big[(n-3)W-4D_2\big].             \tag{62}
$$
For the positive same-root adjacency term, each circle has two pairs of opposite tips and two ordered choices of the common-witness roots, and its other comparison root can be any of $n-4$ labels. For the opposite-root term the endpoints and the intermediate common witness specify an unoriented four-edge path, each counted once. Without the common-witness factor the same-root term is a wedge with $n-3$ choices of comparison root, while orienting one endpoint of each of two disjoint edges as a root gives four choices. This proves (62).

Here is the cancellation on the fluctuation scale. Write $D=2M/n=(n-1)p$, $\delta_x=d_x-D$, $V=\sum\delta_x^2$, $Q=\delta^{\mathsf T}A\delta$, and $R=(\|A\delta\|_2^2-\sum_x d_x\delta_x^2)/2$. Triangle-freeness gives exactly
$$
\begin{aligned}
 P_3&=(D-1)^2M+(D-1)V+Q/2,\\
 P_4+4C_4&=(D-1)^2(W+V)+(D-1)Q+R .
\end{aligned}
$$
For the first, choose the central edge and one remaining neighbor at either end; equality of the two end labels would be a triangle. For the second, choose a middle vertex $z$ and two distinct neighbors, then one other neighbor of each; the only way to repeat a vertex is equality of the two outside endpoints, which counts each circle four times. The mixed term is $(D-1)\sum_z(d_z-1)(A\delta)_z=(D-1)[(D-1)V+Q]$, as $\sum\delta_x=0$ and $\sum(A\delta)_z=V$. The quadratic term in the two endpoint degrees is $R$.

The centered-cycle expansion is
$$
 \mathcal T_p=C_4-pP_3+p^2[(n-3)W+2D_2]
        -p^3(n-2)(n-3)M+p^4N_4.
$$
Here a path of length three belongs to a unique candidate circle; a wedge can use any fourth label, two disjoint edges are opposite in two circles, and a single edge belongs to $(n-2)(n-3)$ circles.

On graphs with $D\sim b\sqrt n$, $V=O(nD)$, $\max d_x=O(\sqrt n)$, and $\|A-p{\bf1}{\bf1}^{\mathsf T}\|=o(\sqrt n)$, the terms $DQ$ and $R$ are $o(n^{5/2})$. In substituting into (62), one may replace $p$ by $D/n$, each $n-j$ in coefficients by $n$, and $D_2$ by $n^2D^2/8$ in the $p^2$-weighted total terms; these changes cost $O(n^2)$. Direct collection then gives
$$
 B_{\rm all}-4(n-3)\mathcal T_p
   =3nD^4-4nD^3-6D^2 W+2DW+3D^2V+o(n^{5/2}).
$$
Using $2W=n(D^2-D)+V$, the $nD^4,nD^3,D^2V$ terms all cancel, and the remaining $-nD^2+DV$ is $O(n^2)$. Consequently
$$
                  B_{\rm all}=4n\mathcal T_p+o_{\mathbb P}(n^{5/2}).        \tag{63}
$$
The replacement of $4(n-3)$ by $4n$ here costs $O(n^2)$: each of the displayed pattern counts and density-weighted terms in $\mathcal T_p$ is $O(n^2)$ on the same good event, except $C_4$ which is $O_{\mathbb P}(n^2)$ by the fixed positive motif bound. Equivalently retain $4(n-3)$ throughout. All the required graph hypotheses hold under $P_n$: use the true degree law, uniform degrees and three-step paths, and the power-saving terminal spectrum. The $p{\bf1}{\bf1}^{\mathsf T}$ centering differs from the nominal one by $o(\sqrt n)$ in operator norm.

## 2. A uniform positive-row-pin bound through the exterior reservoir

For the rest of the proof suppose $Q_n$ is TV-close to $P_n$. The following full-graph good event is typical under both laws: degrees uniformly $(b+o(1))\sqrt n$, edge density $p=(b+o(1))/\sqrt n$, a fraction $e^{-b^2}+o(1)$ of all pairs of codegree zero, and the power-saving nonprincipal spectrum above. The fraction follows by factorial Poisson tests on one or two fixed pairs from the true positive motif moments; overlapping pairs are an $O(1/n)$ fraction. We may also require codegree $\le n^\epsilon$ for any fixed $\epsilon>0$, by choosing the actual thin handoff sufficiently thin and using monotonicity of codegree under deletion. These full-graph facts transfer only as **typical events**, not as relative estimates for rare positive motifs.

For any fixed root pair, independently mask every exterior potential edge with probability $q=n^{-1/2+\eta}$, with fixed $0<\eta<1/8$. Expose the mask, positive exterior graph $F$ on the unmasked positions, the bit $uv$, and $M=m$; leave both root rows unobserved. The available exterior mask $L$ consists of its positions with no $F$-common neighbor. With arbitrarily-high-polynomial probability uniformly at each full graph in the above good event, the hypotheses of the ternary reservoir theorem, §6 hold: crossing expansion $cqn$, noncrossing minimum $cq^2 n^2$, and incident conflict bound $O(q\sqrt n+nq^2+\log n)$. Its proof uses only the deterministic full degree cap and leading edge count before masking, applying here to the graph on $n-2$ labels. Its mask size and cut Chernoff bounds have exponential tails; the conflict bound can be enlarged in its constant at $\log n$ to obtain the indicated failure rate. In addition, uniformly by independent-mask concentration on full zero-codegree positions and on true occupied exterior edges,
$$
       |L|\ge (1-o(1))e^{-b^2}q n^2/2,\qquad
       t_0=m-M(F)-A_{uv}=(1+o(1))b q n^{3/2}/2.                         \tag{64}
$$
The $O(\sqrt n)$ actually occupied root row edges in $t_0$ are negligible. Both displayed tests are criteria of the exposed data.

Fix an arbitrary compatible proposed pair of row neighbor sets $I_u,I_v$, with sizes at most $d_+=(b+\delta)\sqrt n$, $\delta>0$ small and fixed. After pinning rows, the exterior reservoir loses only positions within one of their neighbor sets. Let $L_I$ be the resultant allowed positions with inherited binary and ternary conflicts from $F$. Each cut loses at most $2d_+$ positions per smaller-side vertex and at most $O(n)$ positions total, so the reservoir inequalities remain uniformly valid. Its required size is $t=t_0-|I_u|-|I_v|$, and its target exterior parity has even total (both required root parities agree). Let $\zeta_I$ be its positive ordinary saddle for $t$. The known $\zeta_I\sim t/|L_I|$ and (64) give, uniformly over these rows,
$$
             \zeta_I\sqrt n\le b e^{b^2}+o(1),\qquad
             c\le\zeta_I\sqrt n,\qquad d_+\zeta_I\le\beta<1,             \tag{65}
$$
since $b^2e^{b^2}=\sqrt e/2<1$. Fix $\beta$ with a strict margin, and let $\zeta_+$ be a common upper bound in (65) of order $n^{-1/2}$. We can retain $d_+\zeta_+\le\beta$.

Here is the **positive-pin** consequence: for any prescribed set $J$ of $j\le C_0\log n$ positive compatible row spokes, under the conditional exact-$m$, parity-constrained row law at this exposure,
$$
   \Pr(J\ \hbox{present and both rows capped}\mid\hbox{exposure})
                           \le C\,\zeta_+^j.                            \tag{66}
$$
The constant can depend on $C_0,\delta,\eta$, not on $j$ or the labels. To prove it, from each capped row state containing $J$ delete all $j$ pins. In each of the $a\in\{0,1,2\}$ rows with an odd number of deleted pins, add one fresh placebo neighbor not in the original row, not a pin, and not creating a triangle with the frozen exterior. Each needed row has $\Omega(n)$ available placebo choices: the union of exterior neighborhoods of the capped current row covers at most $d_+^2<(1-c)n$ vertices. If $uv$ is present, also avoid the other row's neighbors; this costs $O(\sqrt n)$ more, and require the two placebo labels distinct if necessary. Resulting row parities are preserved and row sizes do not grow. Given the image, the original rows are recovered from the choices of placebo labels, at most $O(\sqrt n)^a$ possibilities, and the prescribed pins.

The original and modified row states have weights equal to their respective exact-size, parity-constrained exterior completion counts. For a comparison, use the intersection $L'$ of their two eligible-position sets. Compared with the original set $L_I$, only the new placebo restrictions can shrink it, by $O(\sqrt n)$ positions, and on the intersection the inherited constraints agree. It is a subproblem for the image state, whose exterior size is $t+j-a$. At the old saddle $\zeta_I$, deleting $O(\sqrt n)$ variables changes the log partition and the first derivative in log fugacity by $O(1)$: apply the one-variable partition ratio $1+O(\zeta_I)$ from the ternary reservoir proof, and its analytic bound on a fixed log-fugacity disc for the derivative. The unsigned local size probabilities for $t$ and $t+j-a$ at this same activity are therefore in ratio $1+o(1)$; the respective means differ by $O(1)$ and the target shift $O(\log n)$ is $o(\sqrt{|L|\zeta_I})$, so the Fourier-inversion proof of the reservoir's local estimate applies unchanged. The relative parity factor is asymptotically the same $2^{-(n-3)}$ for either feasible even-sum exterior target, including on the intersection, by its uniformly retained cut inequalities. Multiplying by the activity ratio bounds the original completion count divided by the image completion count by $C\zeta_I^{j-a}$. Counting maps and inverse maps multiplies this by $O(n^{-1/2})^a$, which restores the $a$ missing powers within a common constant as $\zeta_+\asymp n^{-1/2}$. Summing over image states proves (66). No ordinary canonical distribution of $M$ or exponential tail on atypical exact sizes has entered this calculation.

## 3. Weighted component tails and usable null averaging

In the following bounds an exterior alternating path or tree has each tip attached to its assigned root; its exterior edges are all in $F$, and there are at most two assignments per connected tree. Such a tree with $l$ edges makes $l+1$ row pins. A path of length $l=O(\log n)$ consequently has total expected count at most $C\sqrt n\,\beta^l$ at a good exposure, with the cap, by counting at most $n d_+^l$ embeddings then applying (66). This also gives an upper bound for the actual paths, on the full good graph event, after averaging the independent mask: for each fixed actual path all its exterior edges are unmasked with probability $1-O(q\log n)$ and the exposure is good with arbitrarily-high-polynomial probability. Thus for each nonnegative summed witness the joint pass probability is at least $1/2$ at large $n$. The same argument applies below for a forest with $O(\log n)$ edges or with two additional marked witness edges. A union bound over the $O(n^2)$ root pairs shows absence of any simple path of length $L_n=C_1\log n$ in any $S_{uv}$ with high probability, for $C_1$ large. This proof works also for adjacent roots because the row pinning allowed $uv$.

For each fixed integer $s$, let $\chi_{uv}=\sum_{C\subseteq S_{uv}}|C|^2$, with the sum over its components. On the no-long-path event,
$$
     \mathbb E_{Q_n}[\chi_{uv}^s;\ \hbox{full good event, no long paths}]
                                    \le C_s n^{s/2}.                     \tag{67}
$$
To see this, the power counts ordered $s$ connected pairs (including equal tips). Group their at most $2s$ marked positions according to component. On each component select paths connecting the marks of length at most $L_n$, take a spanning tree of their union, and prune unmarked leaves. This supplies a forest with $i\le s$ components and total length $O_s(L_n)$, with all leaves marked. A bounded number of marked or branching vertices remains after suppressing unmarked degree-two vertices, so the number of rooted marked shapes of given total length $l$ grows at most polynomially in $l$, with exponent depending only on $s$. For a given shape count at most $n^i d_+^l$ embeddings, then use (66) for $l+i$ pins and at most $2^i$ color choices. Sum $(n\zeta_+)^i\operatorname{poly}_s(l)\beta^l$ over lengths and groups. The independent-mask unmarking argument applies to these witnesses and gives (67). For arbitrarily small fixed $\epsilon>0$, take $s>2/\epsilon$ and union-bound to obtain $\chi_{uv}\le n^\epsilon\sqrt n$ for **all** pairs with high probability.

Next let a pair $x,y$ in the same $S$-component have graph distance at least a fixed $L_0$ there. Count its absolute weight bounded by $c_{\mathrm{ext}}(x,y)+O(1)$ via a shortest path and optionally a common witness $z$ in the exterior. For large fixed $l$, the number of potential length-$l$ frozen paths with a common witness is at most $\operatorname{tr}(A_F^{l+2})$, by closing a path into a walk with two edges. On the full good graph this is at most $2d_+^{l+2}$: the frozen trace is bounded by the full trace, the Perron eigenvalue is at most $d_+$, and the other eigenvalues have a fixed power saving. Make this upper bound a criterion of the exposure for all $L_0\le l\le L_n$, which costs nothing on the full good graph. Applying (66) proves the expected total absolute weight from these distances, divided by $\sqrt n$, is $O(\sum_{l\ge L_0}\beta^l)$, on the full good event and no-long-path event. The same path counting without a witness bounds the $O(1)$ part. The optional witness costs at most two more edges to unmask. Averaging over root pairs and using Markov, then TV closeness, yields the same vanishing weighted tail **in probability in the true law** as $L_0\to\infty$, after $n\to\infty$. No growing-order dynamic motif formula is needed.

We next prove $B_{\rm cross}/n^{5/2}\to0$ under the assumed closeness. Uniformly under the true law, $S_{uv}$ has $(2b+o(1))\sqrt n$ tips (use uniform degrees, negligible max codegree), and its number of edges is at most $P_{uv}^{(3)}=(b/2+o(1))\sqrt n$, where $P_{uv}^{(3)}$ is the number of simple three-edge paths between the roots from the uniform theorem. Thus it has at least $(b+o(1))\sqrt n$ singleton components uniformly, and this typical event transfers. Normalize the contribution of each pair to $B_{\rm cross}$ by $\sqrt n$; gate it to zero when its exposed data fail $\chi\le n^\epsilon\sqrt n$, $\max_{x,y\in S}|c_{\rm ext}(x,y)-(n-4)p^2|\le 2n^\epsilon$, or the at-least-five-odd-components condition. The gates hold simultaneously with high probability. In the exact conditional color law its variance is bounded by
$$
                C n^{2\epsilon}\chi^2/n\le C n^{4\epsilon},
$$
since the combined coefficient between components $C_i,C_j$ is at most $2n^\epsilon |C_i||C_j|$. The exact null mean is zero.

Choose a uniform sample of $k=n^{a+o(1)}$ disjoint root pairs, with $4\epsilon<a<1/4$. The sample mean of the gated full-pair contributions approximates their all-pair mean in probability under $Q_n$: for deterministic pair values the conditional sample variance is at most $C(1/k+1/n)$ times their empirical second moment. Indeed two sampled pairs are independent uniform pairs conditioned on disjointness; the omitted overlap event has probability $O(1/n)$ conditional on either pair, and the inequality $|z_i z_j|\le (z_i^2+z_j^2)/2$ bounds the resulting covariance. The expected empirical second moment is $O(n^{4\epsilon})$ by the exact conditional variance just proved.

With high probability all these selected roots have no edges among themselves, under $P_n$ by a first moment and hence under $Q_n$. Expose the shared exterior after dropping all selected roots, and each pair's sets $S,B$ there. The color flips across the pairs then factor exactly as in the two-root switching test. The same variance cap gives the sample mean of the reduced-exterior, gated contributions $o_{\mathbb P}(1)$ under $Q_n$. Removing the other selected roots only deletes common-neighbor witnesses when the root block is empty; it leaves $S$ and its components unchanged. Averaged over sampled pairs, the raw expected total number of deleted witnesses per pair under the true law is $O(k)$ by the fixed four-edge pin moments (two root spokes and two witness edges). After $\sqrt n$ normalization this vanishes, and the probability statement transfers to $Q_n$. The gates are typical for both versions, since the reduced codegrees only decrease in absolute uncentered size, and the same $\chi$ and odd-component count apply. Thus the all-pair mean of the normalized full contributions tends to zero under both laws, proving the claimed control of $B_{\rm cross}$.

## 4. Within-component contribution and the forced coefficient

For fixed distance $l$, the unoriented alternating terminal paths on $l+1$ distinct tips have number $(1+o_{\mathbb P}(1))b^{2l+1}\sqrt n$ at fixed roots. This follows from the two assignments of side colors and the $2l+1$ positive edges (spokes and path edges), with a factor $1/2$ for orientation. Nonexclusive tips cost an additional edge, or are forbidden; connected specific-pair paths have opposite endpoints exactly if $l$ is odd. The expected count of two distinct paths of bounded length between the same endpoints is $O(1)$ at fixed roots: their union contains a cycle on $j$ tips, needing at least $j$ exterior edges in addition to the $j$ pinned spokes. With a bounded-moment codegree weight the same estimate holds. For second moments of a fixed positive path count the disjoint-tip term factors, and overlap of $s\ge1$ tips shares at most $s$ spokes and $s-1$ path edges, losing at least $n^{1/2}$ compared to the squared scale. The same proof for codegree-weighted counts conditions on the path spokes and edges first: fresh witness codegrees have bounded moments by the factorial method, and for disjoint paths the centered moments factor, with witnesses on other fixed tips costing an extra edge unless already forced. Thus unweighted and weighted fixed-distance sums converge also in $L^1$ at scale $\sqrt n$, sufficient for averaging over the root pairs.

After subtracting $(n-4)p^2=b^2+o_{\mathbb P}(1)$, there are precisely two surviving fixed-distance terms:
- length $1$: opposite colors and no common witness by triangle-freeness, hence weight $+b^2$ times $b^3\sqrt n$;
- length $2$: same color and one already forced common witness; all other witnesses have mean $b^2+o(1)$, giving weight $+1$ times $b^5\sqrt n$.

For length $\ge3$ there is no forced common witness and its independent Poisson mean cancels the centering. Multiple short paths are negligible as just bounded. The weighted component-tail conclusion of §3 now gives
$$
             B_{\rm in}/n^{5/2}\ \longrightarrow\ b^5
              \quad\hbox{under }P_n\ \hbox{if }d_{\rm TV}(P_n,Q_n)\to0,
$$
because the per-pair constant is $2b^5$ and there are $\sim n^2/2$ root pairs. With $B_{\rm cross}=o_{\mathbb P}(n^{5/2})$ and (63), this forces $\mathcal T_p/n^{3/2}\to b^5/4$. Since $N_4p^5/n^{3/2}\to b^5/8$, this is exactly (61). In particular it suffices to solve the remaining **natural true-terminal centered four-cycle** coefficient; the same-count comparison no longer requires a probability lower bound for a canonical exact-size layer. No value for that true coefficient is inferred here.

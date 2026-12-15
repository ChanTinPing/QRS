# Degree and density rates for the random genuine giant hole

**New result, for independent review.** The host left after deleting the exact sampled giant and all its neighbors is substantially more regular than an arbitrary linear-size spectral compression. Both its relative degree variance and its actual edge density are accurate enough for a fixed-subcritical full-block comparison. The proof follows the joint membership flags of finitely many virtual roots, then uses a typical-swap bound for the signed density correction.

## 1. Statement

Use the genuine terminal host $G$, $D=2e(G)/n\asymp r\asymp\sqrt n$, $\lambda_r=rD/n\to\lambda>1$, and notation $S,X,H_X,N_X,s_X$ of 9aaf5992. Let $D_X=2e(H_X)/N_X$, $p_X=D_X/(N_X-1)$, $p_G=D/(n-1)$. In addition to the deterministic good-host inputs there, use $\eta=\max_v|d_v/D-1|\le r^{-a}$, $B+1\le r^\zeta$, and $v_G=n^{-1}\sum_v(d_v/D-1)^2\le r^{-1+\zeta}$, with a fixed $a>0$ and any sufficiently small fixed $\zeta>0$ (the reviewed terminal estimates in b701c9d6 (2)). Then for a fixed $c_*>0$, with probability tending to one, $N_X\asymp n,\ D_X\asymp D$, and
$$
 \begin{split}
 \max_{u\in H_X}|d_{H_X}(u)/D_X-1|&=O_{\mathbb P}(r^{-c_*}),\\
 v_X=N_X^{-1}\sum_{u\in H_X}(d_{H_X}(u)/D_X-1)^2
   &=O_{\mathbb P}\!\left(v_G+\frac{(B+1)\log^{10}r}{r}\right)
       =o_{\mathbb P}(r^{-1/2}),\\
 p_X/p_G&=1+o_{\mathbb P}(r^{-1/2}).
 \end{split}                                                     \tag{1}
$$
All probabilities in the proof below are for the site sample conditional on the good host. The density comparison is to the **actual** terminal density, not the nominal deterministic density. We conclude with the remaining transfer conditions for applying the audited fixed-subcritical adjacency theorem.

## 2. A quantitatively unique large component

We first record a rate strengthening of 7d575536. For every fixed $M>0$, outside probability $O_M(r^{-M})$, there is a component larger than $H_0=\lfloor c_\lambda D/(B+1)\rfloor$ and every other component has size at most $C_M\log r$. This holds at the exact sizes $r,r-1,r-2$ and after forbidding any fixed number of named labels: the forbidden-label condition itself has probability $1-O(1/r)$, so it preserves the stated error.

Here are the changes needed to obtain the rate, rather than just high probability. In 7d575536 the intermediate-size first moment is $C r\exp(-c'_\lambda k)$, so increasing the start $C_M\log r$ makes it $O(r^{-M})$ at both early and final exact sizes. The two product-sprinkle bounds and the all-host sampled-degree cap $b=\lceil\log^2r\rceil$ fail with superpolynomially small probability; the auxiliary graph's subcritical offspring bound yields $O(r^{-M})$ by increasing its logarithmic cutoff and unioning over all $n$ seeds. It suffices to show the existence of **some** early component with at least $\log^2 r$ vertices, not an early law for the linear giant's mass. Try $C'_M\log r$ successive early roots. At each trial choose a uniform unqueried selected label, and explore its component to exhaustion or to $\lceil\log^2r\rceil$ discoveries, terminating all trials on success. Conditional on previous failed trials the unqueried positives are still uniform at fixed remaining number. Forcing a new uniform selected root preserves this rule: on each possible unqueried positive set the event of choosing a specified contained root has the same probability (reciprocal of its size). Before success there are only polylogarithmically many seen positives/processed labels and $D\operatorname{polylog}r=o(n)$ queried sites. Each previously processed distinct neighbor list costs at most $B$ choices in a fresh row, each forced root at most one, and $B\operatorname{polylog}r=o(D)$. Thus the fresh row hypergeometric counts couple uniformly in the capped history to Poisson means at least some fixed $\lambda_->1$, with polylogarithm-over-$r$ error per entire capped trial, by testing fresh bits as in §3 below. Consequently chance of success at each trial conditional on its preceding failures is bounded below by a positive constant (survival of $\operatorname{PGW}(\lambda_-)$). Their joint failure is at most $(1-c)^{C'_M\log r}$. The early first-moment gap now forces a component exceeding $H_0$, and the lower sprinkle joins all such early components. This proves the rate strengthening. The good event also includes the all-host sampled-degree cap, with the same failure budget.

## 3. Uniform finite-root boundary law at a relative degree precision

Put $J_u=\mathbf1_{\{N_G(u)\cap X=\varnothing\}}$. On the large component event of §2, every vertex in $X$ has a neighbor in $X$, so $H_X$'s label indicator is exactly $J$. For $q=r/n$, let $a_u$ be the extinction probability of the multi-type branching process rooted at $u$: an individual labelled $w$ has independently $\operatorname{Pois}(q)$ children of each label in $N_G(w)$. Multiple occurrences of a label are distinct individuals. Let
$$
        a_0=1-y(\lambda_r),\qquad
        K=\lceil\log^5 r\rceil,\qquad
        \delta_r=C K^2(B+1)/r .
$$
For each fixed number $m$ of distinct named virtual roots, the joint law of their $J$-flags is within $O_m(\delta_r)$ TV of independent Bernoulli variables of means $a_u$, uniformly in their labels. In particular adjacency between two named roots is allowed. We give the coupling because dependence at this stage is amplified in the density estimate.

First force the virtual roots out of $S$, at TV cost $O_m(1/r)$. For each root, explore the vertices reachable via an edge from that (unselected) root followed by a path through selected vertices. Stop this root's trial when the total number of distinct reached vertices hits $K$, or exhausts. On §2's good event the root hits the cap if it has a neighbor in the giant. If not, its reachable set comprises at most $b$ sampled components, all nongiant, so its size is at most $b C_M\log r<K$. This reduction holds jointly for the fixed roots. When sequentially running these separate searches, keep all previously exposed membership answers, including positives, and use a fresh within-search reachability set each time.

The exact membership of a *fresh* queried label, conditional on all prior labelled answers and the forced root exclusions, is hypergeometric with probability $(r-\text{known positives})/(n-m-\text{queried})$. At most $m(K+b+1)D(1+\eta)$ labels are queried before the capped searches finish, and at most $m(K+b+1)$ positive sites are given answers on that history. Thus the current fresh-bit probability differs from $q$ by $O_m(K/n)$. Paying this sequentially couples to a shared iid Bernoulli-$q$ membership array with error $O_m(K^2/r)$. Both can be stopped if one row produces more than $b$ positives; this has superpolynomial probability for the size-$r$ law by the host-wide bound, and for the independent array by the binomial tail. Query the full last row, recording its overshoot, so no uncharged positive response remains in a used list.

For a comparison to independent occurrences, give each ideal processed parent its own Bernoulli-$q$ candidate array, replacing these Bernoulli marks by independent $\operatorname{Pois}(q)$ counts at total TV cost $O_m(KDq^2)=O_m(K/r)$ before truncation. Use the first ideal read of a previously unqueried label as its common Bernoulli mark. The ideal rows may be constructed equivalently by first drawing their Poisson totals and then the requisite iid uniform child labels in the parent's neighbor list. All $m$ roots' ideal arrays are independent. Declare a bad role event if an ideal child label equals any earlier ideal role (including any of the virtual roots), or is adjacent to an earlier distinct role other than its own parent. A new child is uniform in at least $(1-\eta)D$ possibilities; a specified earlier label costs at most one and an adjacency to an earlier role distinct from the parent costs at most $B$. Process siblings in draw order and use the same test, ignoring edges between the virtual roots themselves. Thus the chance of any bad ideal role event before the capped searches finish is $O_m(K^2(B+1)/D)$.

On its complement, no proposed new child was tested by a different earlier focus: that would make an extra edge to that earlier focus. Equally, if an earlier positive site is adjacent to the current focus, it is its already known parent, parent-child birth edge on the existing traversal, or a forbidden extra edge between existing roles. In a parent-first search the already processed site's only not-yet-born neighbors are its newly created children, not existing positive labels in a fresh row. The known parent is deliberately omitted as a new discovery in the real search; the ideal array uses it only if it attempts a collision, already paid. This proves agreement inductively, including between searches: two ideal role trees have no cross positive edges, so earlier answers on overlapping neighbor lists either are both negative or are discarded known-parent cases within the same tree. The terminal overshoot is recorded on both sides. This argument pays repeats of positive labels via the role event and never assumes independence of all candidate lists.

Uniform near-regularity sandwiches each branching process between ordinary Poisson means $\lambda_r(1\pm\eta)$. In particular $\max_u|a_u-a_0|\le C\eta$. Conditional on extinction, its offspring law at $w$ is independent $\operatorname{Pois}(q a_z)$ along neighbors $z$: tilt the independent original offspring by the product of their extinction probabilities and normalize. Its row sums are at most $q\Delta (a_0+C\eta)<1-c_\lambda$. Thus conditional total progeny has a uniform exponential tail, and the difference between failing to hit $K$ and extinction is $O(e^{-c_\lambda K})$. This closes the finite-root assertion.

Writing $A$ for host adjacency, the fixed point is $a=h(a)$, $h(x)=\exp(qA(x-\mathbf1))$ coordinatewise. On the segment between $a$ and $a_0\mathbf1$, the Jacobian has operator norm at most $(a_0+C\eta)q\Delta<1-c_\lambda$. The vector $h(a_0\mathbf1)-a_0\mathbf1$ has normalized $\ell^2$ norm at most $C\sqrt{v_G}$, by applying the mean value theorem to the degree at each site. Hence
$$
             \|a-a_0\mathbf1\|_2\le C\sqrt{n v_G}.             \tag{2}
$$

## 4. The degree RMS and uniform degree error

Set $F_u=(A J)_u$. Conditional on $G$, §3 gives $|\mathbb E J_u-a_u|=O(\delta_r)$ and $|\mathbb E[(J_u-a_u)(J_w-a_w)]|=O(\delta_r)$ for $u\ne w$, with diagonal bounded by a constant. Therefore
$$
  \frac{\mathbb E\|A(J-a)\|_2^2}{nD^2}=O(D^{-1}+\delta_r),
 \qquad
  \frac{\|Aa-a_0D\mathbf1\|_2^2}{nD^2}=O(v_G),                \tag{3}
$$
the latter from (2), $\|A\|_{\rm op}\le\Delta$, and the given degree variance. On $H_X$, $F_u$ is its degree. Restricting the squared deviation about $a_0D$ to $H_X$, $N_X\asymp n$ by 9aaf5992, and recentering only decreases the sum of squares. This yields the middle line of (1).

To prove the needed simultaneous supremum, first fix $u$ and forbid it from the sample. For a uniformly random size-slice swap between $S_1,S_2$ of sizes $r$ (or $r-1$), their common one-smaller set $S_0=S_1\cap S_2$ is uniform outside $u$. Except with probability $O_M(r^{-M})$, §2 gives $S_0$ a largest component larger than $H_0$ and all others of size $O_M(\log r)$. Adding one site can merge at most $b$ of these small components. If it does not hit the old giant its new component cannot be as large as $H_0$; otherwise the new largest is the old largest plus only $O_M(b\log r)$ labels. Thus the two largest components differ by $O_M(\log^3 r)$ labels. The boundary-mask difference is supported on their host neighborhoods, so $|F_u(S_1)-F_u(S_2)|\le L=C_M B\log^3 r$ (or $C_M(B+1)\log^3 r$) by the distinct-pair codegree bound, since $u$ is not in either sample. Also $|\sum J(S_1)-\sum J(S_2)|\le C_M D\log^3 r$, with no need to forbid $u$.

We use the following elementary typical-swap concentration. If $f$ on a uniform size-$s$ slice has $|f|\le M_0$ and a uniform random swap violates $|\Delta f|\le L$ with probability at most $b_0$, expose the selected labels in uniform order and couple next-choice completions by a transposition. The two completed sets are identical or form a uniform swap, unconditionally on the exposed prefix, by permutation invariance. The actual Doob increment in absolute value is at most $L+2M_0 p_i$, where $p_i$ is the conditional completion-swap violation probability given the current prefix and realized next choice, averaged over a fresh alternative next choice. Each $\mathbb E p_i\le b_0$. An increment exceeds $L+1$ with probability at most $2M_0 b_0$. Clip each increment by setting it to zero on this event, then subtract its conditional mean. The clipped increments have absolute value at most $2(L+1)$; the expected sum of the absolute compensators is at most $4s M_0^2 b_0$. A union bound and Markov at level 1 for that compensator allow Azuma for the centered clipped sum, with total additional failure $O(s(M_0+M_0^2)b_0)$. Here $b_0$ can be made smaller than any inverse power at the expense of the fixed $L$ constant, whereas $M_0\le n$.

It follows, after unioning over $u$, that the $F_u$'s are within $O_M((B+1)\sqrt r\log^4 r)$ of their own means for all vertices not selected, with probability $1-O_M(r^{-M})$. The same per-vertex statement applies to $S\setminus\{u\}$ conditional on $u\in S$, using the size-$(r-1)$ forced-exclusion slice. For selected $u\in H_X$, removing $u$ cannot change the largest component, so it gives the same $F_u$ on the unique-large event. The means in each forced-exclusion slice differ from $a_0D$ by $O(D[\eta+\delta_r+1/r])$: apply §3 and the uniform bounds on $a_u$, and the forced-exclusion condition changes a degree-bounded expectation by at most $O(D/r)$ because the forbidden label was sampled with probability $O(1/r)$. This holds at sample size $r-1$ as well with $a_0$ shifted by $O(1/r)$. For $\sum J$ the same concentration gives normalized fluctuation $O_M(r^{-1/2}\log^4 r)$ about its mean, which is $a_0+O(\eta+\delta_r)$ by §3. Consequently, reducing $c_*>0$ if necessary, with any fixed polynomial confidence,
$$
 \max_{u\notin S}|(A J)_u-(D/n)\sum J|\le C D r^{-c_*},
 \qquad
 \max_{u\in H_X} |F_u-a_0D|\le C D r^{-c_*}.                  \tag{4}
$$
This proves the first line of (1). In the first estimate rows at selected vertices are deliberately excluded; two-sided swaps below charge these separately.

## 5. Signed density fluctuation

Let $E=A-(D/n)\mathbf1\mathbf1^\top$ and $Q=J^\top E J/(nD)$. By §3,
$$
                      |\mathbb E Q|=O(v_G+\delta_r+1/n).       \tag{5}
$$
Indeed the deterministic part $a^\top E a/(nD)$ is $O(v_G)$ by (2): $E\mathbf1$ is the old centered degree vector, $\mathbf1^\top E\mathbf1=0$, and $\|E\|_{\rm op}\le C D$. The off-diagonal errors in $\mathbb E[J_uJ_w]-a_u a_w$ are $O(\delta_r)$, paired with $\sum|E_{uw}|=O(nD)$; the diagonal error costs $O(1/n)$, because $E_{uu}=-D/n$.

For a typical random swap, (4) holds at both ends, and the common one-smaller sample is good as above. The support of $\Delta J$ has size $O(D\log^3 r)$. Among these support labels, only $O(\log^5 r)$ are selected at either swap endpoint: each of the $O(\log^3 r)$ changed giant labels has at most $b+1$ neighbors in each endpoint sample, using the cap on their common set. The exact difference identity
$$
          Q(S_2)-Q(S_1)
           =(\Delta J)^\top E(J(S_1)+J(S_2))/(nD)
$$
then gives absolute difference $O(r^{-1-c_*}\log^3 r+r^{-2}\log^5 r)$, with arbitrary polynomial confidence. The first term uses the **unselected** rows in (4), the second the crude $O(D)$ row bound at the few selected sites. On the bad event both $Q$'s are bounded in absolute value by a constant. The slice Efron–Stein inequality, obtained by the same Doob transposition argument and Jensen, is $\operatorname{Var}Q\le(r/2)\mathbb E|\Delta Q|^2$. Hence $\operatorname{Var}Q=o(1/r)$. With (5), $Q=o_{\mathbb P}(r^{-1/2})$. On the large component event,
$$
       \frac{2e(H_X)}{N_X^2}
             =\frac Dn\left(1+\frac{Q}{(N_X/n)^2}\right).
$$
The $N_X-1$ versus $N_X$ correction is $O(1/n)$ relatively. This proves the last line of (1).

## 6. What can now be transferred

The conditional sample outside the exact giant has size $s_X$ and deterministic host $H_X$ up to $O(1/r)$ TV, by 9aaf5992. Its mean parameter tends to $\mu<1$; (1) supplies the uniform degree and variance inputs of 7f5fb8f5 §§1–4, and the codegree bound is inherited. The final density replacement ${p_X}$ by $p_G$ for the direct graph would cost $o(1)$ TV: the product-edge Hellinger budget is $O(r(p_X/p_G-1)^2)$, and conditioning on no triangles costs only a bounded factor. This is not a nominal-density TV claim.

For an application of the full fixed-subcritical **census** proof to $H_X$, one must also supply its conditional cyclic and finite-lattice inputs, rather than cite that theorem for an unrelated host. The finite-tree local theorem has a deterministic host formulation, and the cycle inputs are accessible: §3's fixed-root version gives probability $a_0^j+o(1)$ of retaining all labels in each fixed distinct $j$-role image. For any fixed triangle-free pseudoforest, its ambient host count and two-copy overlap estimates as in c886d8bc §3 then show that the count in $H_X$ is its ambient count times $a_0^j+o_{\mathbb P}(1)$. The powers agree with $N_X\sim a_0 n,\ D_X\sim a_0D$. For complex fixed connected templates only an upper bound is needed, inherited by taking positive copies in the original host and using $s_X/N_X=O(r/n)$. This gives a route to the remaining conditional cyclic catalogue with the inherited spectral trace tail. The present note establishes the random-hole rates and identifies these transfers; it does not assert the final full-adjacency stitching without checking that census chain.

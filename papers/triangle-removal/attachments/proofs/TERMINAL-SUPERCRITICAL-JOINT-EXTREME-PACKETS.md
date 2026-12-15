# Joint supercritical extreme packets: giant kernel chains and nongiant trees

**New result, for independent review.** At fixed supercritical actual density the rare largest nongiant component packet and the rare longest giant-kernel chain packet have independent Poisson references in their respective discrete windows. The joint TV limit is the same in the genuine exact site sample and the direct independent-edge block conditioned to be triangle-free. We first prove the direct chain law at its lattice scale, and then combine the packets using exact conditioning after planting isolated trees.

## 1. Statement

Use $D\asymp r\asymp\sqrt n$, $p_G=D/(n-1)$, $\lambda_r=rD/n\to\lambda>1$, and the true good-host assumptions of [1d3b4e5e](TERMINAL-SUPERCRITICAL-KERNEL-CHAIN-EXTREMES.md) and [c7759793](TERMINAL-SUPERCRITICAL-SECOND-COMPONENT-EXTREMES.md), including polynomial relative degree and spectral errors, $B\le r^\zeta$ for a fixed $\zeta<1/3$, and the uniform simple length-three path supply. Let $y_r=1-e^{-\lambda_r y_r}\in(0,1)$, $\mu_r=\lambda_r(1-y_r)$, $a_r=\lambda_r y_r^2(1-\mu_r)/2$, and $\gamma_r=\lambda_r-1-\log\lambda_r$. Use separate integer thresholds $k_C,k_L$ with
$$
 k_C=\frac{\log r-\tfrac52\log\log r}{\gamma_r}+O(1),
 \qquad k_L=\frac{\log r}{-\log\mu_r}+O(1).
 \tag{1}
$$
In the common observation, retain (i) the unlabelled-shape bag of nongiant components of size at least $k_C$ and (ii) the count of giant-kernel edges at each expanded length at least $k_L$. The joint law is TV-close to the **product** of the following two references:
$$
 \begin{array}{ll}
 \text{nongiant components:}&
     \operatorname{Pois}(r\kappa_\ell(\lambda_r))\quad(\ell\ge k_C),
       \text{ with independent uniform Cayley marks};\\
 \text{giant chains:}&
     \operatorname{Pois}\!\left(a_r r\mu_r^{k_L-1}(1-\mu_r)\mu_r^j\right)
        \quad(j=\ell-k_L\ge0).
 \end{array}                                                    \tag{2}
$$
Within each reference the stated length counts are independent. Here $\kappa_\ell(u)=\ell^{\ell-2}u^{\ell-1}e^{-u\ell}/\ell!$. In the genuine exact site sample, the statement holds conditionally on good terminal hosts. In the direct comparison it holds in $G(r,p_G)\mid\mathrm{TF}$; it also holds without the direct triangle veto. In particular the two discrete extreme CDFs multiply up to $o(1)$ at the windows (1), with precisely the unconditional references in their respective fixed lattice positions. Neither the joint endpoint pairing of the extreme chains nor the entire giant or remainder is observed here.

## 2. Direct giant-chain lattice law with the triangle veto

The proof works for $H\sim G(R,p)$, $R\asymp r$, $Rp\to\lambda>1$; put $u_R=Rp$ and use the corresponding $y,\mu,a$ in its version of (2). Only at the end set $R=r,p=p_G$ and replace $rp_G$ by $\lambda_r$, which differ by $O(1/n)$.

**Ordered proposals.** Fix $d\ge1$ and finitely many chain offsets. For pairwise-distinct endpoints, first name the $2d$ ordered endpoints, then remove them. The untouched $s=R-2d$ labels form an ordinary independent-edge graph, with $u_s=sp$. For the $i$-th proposed chain require an isolated outside tree $X_i$ with ordered attachment roles $a_i,b_i$ at distance $h_i=\ell_i-2$. In the full graph put in the two designated endpoint-to-role edges, forbid all other root-to-tree edges (including between a root and other proposed trees), and forbid edges among the named roots. Those exactly prescribed edges have probability
$$
                            p^{2d}(1-p)^{O_d(\,\sum_i |X_i|+1\,)}.
 \tag{3}
$$
All other root-to-outside edges remain untested.

We may restrict to tree sizes at most $K_0=\lceil\log^2R\rceil$, even when using fixed factorial orders. Indeed with superpolynomially small exception the maximum degree in the outside independent-edge graph is at most $b_0=\lceil\log^2 R\rceil$. Every larger tree component would have a deepest rooted subtree in the size range $[K_0,1+b_0K_0]$ with at most one edge to the rest, by rooting the tree and picking a deepest vertex whose descendant subtree has at least $K_0$ vertices. For each size $k$ in that range, the independent-edge expected number of induced tree sets with at most one edge to the rest is at most $C(1+k)s\kappa_k(u_s)$: relative to the isolated-tree probability the one-edge option adds at most $k(s-k)p/(1-p)=O(k)$, and the remaining tree-count correction is $1+o(1)$ uniformly for polylogarithmic $k$. The sum is superpolynomially small because $u_s-1-\log u_s$ is bounded away from zero. An a priori polynomial bound on all named fixed-order configurations then pays the discarded histories. The same is true under the triangle veto, whose probability is bounded below.

For separate trees of logarithmic-square sizes, their simultaneous isolated embedding weight is $1+o(1)$ times the product of their usual isolated Cayley weights. This follows by multiplying the independent required and forbidden edge probabilities and using the falling factorial of their total vertex count; both disjointness and double counting absent cross edges change the product by $1+o(1)$ uniformly. This statement is relative for each tree and each role-distance list *before* summing against the rare distance weights. The total two-ordered-role weight for distance $h$ is
$$
                s(1-y_s)\mu_s^h,\qquad
           \mu_s=u_s(1-y_s),\quad y_s=1-e^{-u_sy_s}.
 \tag{4}
$$
For (4), $\kappa_j(u_s)=(1-y_s)\kappa_j(\mu_s)$; the law with mass $j\kappa_j(\mu_s)$ is the total size of subcritical Poisson branching. Conditional on size a uniformly rooted Cayley tree has this branching shape, so the sum over two ordered roles is the size-biased sum of expected generation $h$, namely $\mu_s^h$. This is also the identity in 0f6e1b31. The excluded $j>K_0$ tail of this weight is superpolynomial by its extra $j^2$ times exponential size bound, in particular $o(\mu_s^{h})$ for each fixed offset in (1).

**Certification in the actual direct giant.** Fix the orientation, all tree labels and roles, and the exact positive/negative tests in (3) and in tree isolation. The remaining $W$ labels induce exactly $G(|W|,p)$, independent of all fresh root-to-$W$ edges. Uniformly over the pinned packets, $|W|=R-O_d(\log^2 R)$. If also conditioning on $\mathrm{TF}$ in $W$, this is exactly the direct conditioned law on $W$; the fresh root edges are still independent. Under either law the giant in $W$ has size $(y+o_{\mathbb P}(1))R$, $y=y(\lambda)$, and every other component has size $O(\log R)$ with high probability. These ordinary supercritical properties transfer to the conditioned $W$ law by the positive no-triangle probability. The nongiant non-tree mass in $W$ is $O_{\mathbb P}(1)$: on the logarithmic bound, its expectation upper bound for counts in that size range follows by counting a selected spanning tree with an extra chord, bounding the chord by $k^2p$, and summing $C\sum_k k^3pR\kappa_k(|W|p)=O(1)$. The giant-size/error statements are uniform for the indicated $|W|$, since $|W|p\to\lambda$ uniformly.

Given such $W$, pairs of distinct root edges hitting the *same nongiant component* have expected count at most $C_d p^2\sum_{C\ne C_1}|C|^2=O_d(\log R/R)$; this includes two edges from one root and the same outside vertex hit from distinct roots. The probability of any root edge to a nongiant non-tree component is $o(1)$ by its tight mass and the independence of fresh root edges. Thus all the finite components reached by roots are, with high probability, trees with only one attaching root edge and cannot supply any core edge. Restoration of the roots and planted chain trees changes other component masses by at most a polylogarithmic amount with high probability (each root has tight degree into $W$); the giant in $W$ stays in the unique full giant.

Each named root has an independent $\operatorname{Bin}(|C_1(W)|,p)$ count of direct edges into the giant of $W$. On the clean event just proved, each proposed endpoint must have at least two such edges to be a genuine kernel endpoint: it already has exactly one edge into its designated planted chain and no other potential core edges. These two edges are also sufficient. A simple path in the connected $W$-giant between their two distinct neighboring vertices gives a cycle through the root; the planted path joining two such roots is in the core as well because the union with the two cycles contains a subgraph of minimum degree at least two. Its internal degrees there are exactly two, by the isolated tree and attachment tests. Hence under either $W$ law the joint certification tends to
$$
            \beta^{2d},\qquad
            \beta=\mathbb P\{\operatorname{Pois}(\lambda y)\ge2\}
                 =y(1-\mu).
 \tag{5}
$$
This does not assume that placement of other core edges of the giant is independent.

**Pass from the residual veto to full triangle-freeness.** No triangle touches the designated forest when the tests hold: its only root edges have the stated unique hits and root-root edges are absent. Any triangle outside $W$ must then use a named root and two vertices of $W$. Its expectation in the untouched ordinary law is $O_d(R^2p^3)=O_d(1/R)$; under the $W$ veto this still gives $o(1)$ by its positive probability. The $W$-veto probability itself tends to $e^{-\lambda^3/6}$, uniformly in the pinned packet, by ordinary triangle factorial moments; the full unpinned direct probability has the same limit. Consequently the probability of certificate and full veto after pinning, divided by the full original veto probability, is $\beta^{2d}+o(1)$ uniformly. This is an explicit relative constant calculation on the planted law, not contiguity used to infer (5).

**Factorial overlap and offset tails.** For a genuine collection of distinct nonloop chains with overlaps among endpoints, let there be $b<2d$ distinct endpoint labels. Remove all of them. The $d$ interiors with their attached trees are distinct isolated components; a tree off the core cannot attach at two core vertices because the path between attachments, together with the core, would have minimum degree at least two. The shape and distance sum has size $O(R^d\mu_R^{\sum h_i})$. At most $O(R^b)$ ways name the $b$ endpoints and the $2d$ required attachment edges are all distinct, even if two chains are parallel. Thus the overlap bound is $O(R^{b-d}\mu_R^{\sum h_i})=o(1)$ at fixed offsets, after dropping any eligibility or veto but dividing by its positive probability for an upper bound. For loops of these lengths the ordered endpoint count is $O(R)$, two distinct positive attachment edges cost $p^2$, and the tree sum is $O(R\mu_R^h)$, giving $O(\mu_R^h)$. The two roles are distinct for the logarithmic lengths at issue. The discarded large trees are covered by the superpolynomial bound above uniformly in the named roots.

For the disjoint main term, multiply the distinct-root ways by (3), the product of (4), and (5), and divide by $2^d$ to forget orientation. With $\mu_s=\mu_R+O(1/R)$, both the powers at logarithmic distances and the prefactors can use $R$; also $\lambda^2(1-y)\beta^2/2=\lambda y^2(1-\mu)^2\mu/2$. This gives the product Poisson factorial moments of (2) at the fixed offsets. Counts above offset $J$ have mean at most $C R\mu_R^{k_L+J-2}+o(1)$ from the same positive proposal bound without eligibility, plus the vanishing loop contribution; sum the geometric distance weights and use $\mu_s^h/\mu_R^h=O(1)$ for $h\le R$. Thus all offsets are jointly approximated in TV, using factorial moment determinacy and discreteness on finite vectors, followed by the tail bound. Varying mean parameters cause no difficulty: every subsequence has a further subsequence along which $R\mu_R^{k_L-1}$ converges, and the limits are the corresponding finite Poisson laws. This proves the direct chain theorem, including its exact TF-normalized prefactor.

## 3. The true giant chain law is stable under the nongiant tree planting

Fix any $m$ and compatible exact label images of $m$ isolated trees from the size range $[k_C,C\log r]$, forming a set $X$ of $b=O_m(\log r)$ labels. Compatibility includes no edges between the trees. In the genuine host, the event that these are sampled components is exactly
$$
              S\supseteq X,\qquad S\cap(N_G(X)\setminus X)=\varnothing.
$$
Conditional on this event, $S\setminus X$ is exactly the uniform $(r-b)$-subset of $V\setminus(X\cup N_G(X))$. There is no division by the rare probability of observing this packet after that change of sample space. Write $G^-$ for the remaining host, $n^-=|V(G^-)|$, $D^-$ for its mean degree, and $s=r-b$. The removed set has size $O(bD)$; for every remaining vertex the lost degree is at most $b(B+1)$ by distinct-focus codegrees. The codegree bound persists, simple three-edge path loss for each remaining pair is bounded by $2b(B+1)B=o(D)$, and the maximum simple three-step count cannot increase. The normalized adjacency spectral bound persists: compress $A/D-\mathbf 1\mathbf 1^{\!\top}/n$ to the remaining set, then replace $D$ by $D^-$ and $n$ by $n^-$. The additional operator error is at most $C[b(B+1)/D+bD/n]$, since the rank-one term has norm $O(1)$ and the adjacency norm is at most the maximum degree. Thus polynomial input rates, including uniform degree, hold at possibly reduced positive exponents uniformly over the prescribed forest. These are exactly the deterministic input bounds for the giant-chain law of 1d3b4e5e, including the path-mixing bound required in its overlap section. The remaining host need not be the output of another deletion process.

Put $\lambda_s^-=sD^-/n^-$. The bound
$$
                |\lambda_s^- -\lambda_r|
                    =O\!\left(\frac{(B+1)b}{r}\right)
                    =o(1/\log r)
 \tag{6}
$$
preserves the lattice intensity at the **same** $k_L$. The functions $\mu(\lambda)$, $\log\mu(\lambda)$ and $a(\lambda)$ are smooth on a fixed compact interval in $(1,\infty)$, and $s/r=1+o(1)$. The total intensity and normalized geometric mark law thus both change by $o(1)$ in TV for the Poisson packet (couple the totals and then the individual geometric marks). Uniformity of the genuine chain theorem follows from its deterministic hypotheses, by the subsequence principle if desired. Its giant is linear with high probability, uniformly over these holes; restoring $X$ restores only isolated trees of logarithmic size, so does not change that giant and its chains. This proves that the true chain packet conditional on each such planted isolated tuple is uniformly $o(1)$ from the same reference on the original scale.

For the direct block the corresponding conditioning, inclusive of its original TF veto if present, leaves exactly $G(r-b,p_G)\mid\mathrm{TF}$ after deleting the planted labels. Internal planted and cross edges have already been fixed and cannot contain a triangle. The theorem of §2 applies on that remainder, with the analogous parameter shift $O(bp_G)=o(1/\log r)$ and the same cutoff $k_L$.

## 4. A Janossy argument retaining the giant mark

In either model let $W_C$ be the tree component measure on the size window $[k_C,C\log r]$, and $Y$ the entire chain packet. Write $\nu_r$ for the reference tree intensity on the growing alphabet of sizes and shapes, and $\rho_r$ for the chain-packet distribution. For each fixed order $j$, sum over the exact compatible forests giving the ordered $j$-tuple of distinct components. By §3 the conditional law of $Y$ for each summand is uniformly $o(1)$ from $\rho_r$. The summed total weight is bounded by [c7759793 (7)], so the mixed factorial measure of $(W_C,Y)$ has $\ell^1$ distance $o(1)$ from $\nu_r^{\otimes j}\otimes\rho_r$. For $j=0$ this is the marginal chain theorem.

Use inclusion-exclusion for the event that no further tree component occurs in the roster, keeping the chain packet as an additional mark. Pointwise Bonferroni inequalities act on the ordered tuple and the indicator of a prescribed value of $Y$; after summing over both, the error at the next omitted order is at most the ordinary bounded-intensity factorial moment divided by its factorial, just as in c7759793 §3. Thus the growing-alphabet Janossy argument gives TV to the product law. Taking $C$ large, the logarithmic remainder and the rare non-tree bound of c7759793 identify $W_C$ with the requested nongiant packet up to $o(1)$; the reference tail above $C\log r$ is $o(1)$ as well. The independence here is between these two observable extreme packets. It is not a statement about conditioning on an entire typical remainder (whose forbidden neighborhood is much larger than the fixed-order logarithmic holes used in §3).

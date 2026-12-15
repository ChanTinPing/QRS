# Lattice extreme chain lengths of the genuine giant kernel

**New result, for independent review.** The long-chain counts at the extremal threshold in the genuine fixed-supercritical sample have a marked Poisson approximation. This gives the discrete maximum distribution, not a continuous Gumbel claim.

## 1. Statement

Use the good terminal host and uniform exact $r$-site sample, with $\lambda_r=rD/n\to\lambda>1$ fixed, as in 5363e5ec. Put $y_r=1-e^{-\lambda_r y_r}$, $\mu_r=\lambda_r(1-y_r)$, and
$$
                    a_r=\frac{\lambda_r y_r^2(1-\mu_r)}{2}.
$$
For an integer threshold $k_r$ with $r\mu_r^{k_r-1}=O(1)$, record every expanded kernel edge with original length at least $k_r$, by its integer excess $m=\ell-k_r$. The entire count vector on $m=0,1,\ldots$ is within $o(1)$ TV of independent Poisson variables with means
$$
           a_r r\mu_r^{k_r-1}(1-\mu_r)\mu_r^m.              \tag{1}
$$
Here all claims are conditional on the fixed genuine good host inputs. In particular, for $L_{\max}$ the maximum expanded kernel length,
$$
                 \mathbb P(L_{\max}<k_r\mid G)
                          =\exp(-a_r r\mu_r^{k_r-1})+o(1).   \tag{2}
$$
The informative threshold window is $k_r=\log r/(-\log\mu_r)+O(1)$. The lattice integer $k_r$ remains in the exponent; no continuous extreme-value limit is claimed. This is an extreme length statistic, not a parameter for the whole kernel pairing or a result with a moving supercritical mean.

## 2. The disjoint long-tree proposal measure

Use the proposals of e737aa08 §1: for a nonloop edge, remove its distinct ordered endpoints $u,v$. The proposed chain interior with its hanging trees is one isolated tree $X$ in the outside sample, with ordered attachment roles $a,b$, the unique respective hits of $u,v$ in $X$. For a proposed expanded length $\ell$, prescribe $\operatorname{dist}_X(a,b)=\ell-2$. Only tree sizes less than $K_0=\lceil\log^2 r\rceil$ are needed. In each exact outside sample obtained by deleting a fixed number of marked sites the probability of any larger tree is superpolynomially small by 3fe1b5e7 §2, and fixed-order counts are polynomially bounded there.

For clarity, the relative disjoint proposal calculation of e737aa08 §1 extends to any fixed list of $d$ separate trees and $2d$ roots with all lengths in this logarithmic range. Apply the exact ordered site Palm with outside size $s=r-2d$; the root factor is $(r)_{2d}/(n-s)_{2d}$. For every fixed list of shapes and roles satisfying the desired distances, take independent stationary host tree walks. Single-role marginals are bounded by $C/n$ regardless of how large a within-tree role distance is. Within a tree, collision and chord failures cost $O((B+1)k^2/D)$ for its $k$ vertices by the parent-first reveal. Cross collisions or cross edges between distinct trees cost $o(1)$ by independent role marginals. Given the compatible tree images, choosing a root from its designated attachment neighborhood hits another tree label with probability $O((B+1)\sum k/D)$; repeated marked roots and host edges between different marked roots have similarly vanishing probabilities after their own tree-label collisions have been excluded. Thus the $2d$ root choices have count $D^{2d}(1+o(1))$ uniformly, with root-root edges forbidden on its same $1-o(1)$ fraction if desired. The exact quiet boundary weight of the full forest is $1+o(1)$ times the usual $q^{\sum k}e^{-\lambda_s\sum k}$, $q=s/n,\lambda_s=sD/n$, uniformly over these logarithmic forest shapes. These are estimates for each **already distance-marked** shape list, so they remain relative after summing against rare role-distance weights.

For each prescribed distance $h$, the isolated-tree shape intensity for those ordered roles is
$$
                               s(1-y_s)\mu_s^h,
       \quad y_s=1-e^{-\lambda_s y_s},\quad \mu_s=\lambda_s(1-y_s),
                                                               \tag{3}
$$
before the negligible $K_0$ truncation. This is the Cayley/PGW generation count of 0f6e1b31 (3)–(4). In the extremal window the omitted $O(e^{-c\log^2r})$ part is negligible relative to $\mu_s^h\asymp r^{-1}$ for every fixed excess length. Replacing $s$ by $r$ in these powers costs $1+o(1)$ since $\log\mu_s-\log\mu_r=O(1/r)$ and the distances are logarithmic. Thus the expected disjoint ordered proposal count for distances $h_i=\ell_i-2$, bounded integer offsets above the extremal threshold, is
$$
       (1+o(1))\frac{(r)_{2d}D^{2d}}{(n-s)_{2d}}\,
                \prod_{i=1}^d s(1-y_s)\mu_s^{h_i}.          \tag{4}
$$
We next identify the *true* core-eligibility probability in this proposal measure.

## 3. Upper and lower certification at a true core root

Let $y=y(\lambda)$, $z=\lambda y$, and $\beta=\mathbb P(\operatorname{Pois}(z)\ge2)>0$. For any fixed $d$, in the disjoint normalized proposal measure of §2, the probability all proposals are actual kernel edges tends to $\beta^{2d}$. The lower and upper bounds use the same isolated complement law, but different directions of certification.

Fix the eligible labelled forest and all the $2d$ marked roots. The outside pool removes that forest and its entire exterior boundary, plus these marked roots; its selected sites form an exact uniform subset. This is a conditional site law, not a division by the probability of isolation. As in e737aa08 §2, it is a good arbitrary logarithmic hole with uniform degrees: each remaining or marked label loses at most $O((B+1)\sum k)$ neighbors, all-pair three-step paths lose $O(B(B+1)\sum k)=o(D)$, and the codegree bound persists. We use only packets with no cross-root tree hits or root-root edges, up to the uniform relative errors already accounted for in (4).

**Necessary supports in the ordinary full sample.** Reveal all selected outside neighbors of the marked endpoints. On the bounded-cap event with no shared seed (probability of a shared selected seed is $O_d(B/D)$), their seed counts couple to independent $\operatorname{Pois}(\lambda)$. From each seed run the true separate truncated BFS in the full outside sample, reserving all other seeds and all marked labels, stopping each at $K=\lceil\log^{10}n\rceil$ discoveries or exhaustion. The exact-size count comparisons of e737aa08 §2, now with no early thinning, give independent survival-to-threshold decisions of probability tending to $y$. The comparison is on a fixed seed-number cap which can be sent to infinity after the sample limit. Count errors accumulate over only polylogarithmically many parents; a fixed $\lambda\pm h'$ Poisson sandwich handles the unspecified convergence rate $\lambda_r\to\lambda$.

Also check the actual extra edges, not only these counts. Seed-seed adjacency, an edge from a reached label to a reserved nonparent root, or an unwanted edge between the different reached trees costs $O(B/D)$ at the later uniform label, hence $o(1)$ over the cap. The originally forbidden outside edges into any proposed tree are absent by the packet isolation itself. Thus an exhausted branch, which has processed every reached vertex, is a whole finite tree in the outside sample. After restoring all marked roots and planted trees, it can touch the rest only by its single designated seed edge. A previously known selected vertex adjacent to it would have been an extra edge of the types just checked; an unqueried one would have been discovered before exhaustion. This rules out a second support through the other root, a returning finite cycle at the same root, or passage between two different proposed trees through an exhausted branch. In particular the seed edge of every exhausted branch is outside the actual core, even when other successful branches may later meet each other.

A genuine kernel endpoint of a proposed chain has at least two other incident core edges. Besides its single chain edge it has no extra hit into its own or another planted tree and, on the clean packet, no edge to a different marked root. Hence both other core edges must lead to successful outside seeds. This gives the required **upper** bound $\beta^{2d}+o(1)$, with no requirement that a successful branch actually joins the giant. The argument only uses that unsuccessful branches exhaust their component and cannot support a core edge. It is not an inference from a one-root survival rate alone.

**Sufficient supports by thinning and sprinkling.** Fix $1/\lambda<\theta<1$ and use one common independent early thinning at rate $\theta$ of the selected outside labels. In this early sample the same stopped branch count calculation gives independent thinned success counts with mean $\theta\lambda y(\theta\lambda)$ at the distinct marked roots. Let $\beta_\theta$ be the resulting probability of at least two. If every endpoint has two such supports, complete the late connection as in e737aa08 §3, simultaneously for the bounded number of marked endpoints. Conditional on the complete early subset, the late labels are an exact uniform subset of its complement in the fixed conditioned hole. A smaller independent Bernoulli sprinkle there joins every $K$-site supporting early component to the early giant, with conditional error bounded by $\exp(-cK/\log^4 n)$ per test from the three-step path witnesses. The old early giant sits in the outside giant for the full exact outside sample. Restoring the bounded number of planted logarithmic trees and marked roots cannot create another comparably large component: all restored tree interiors are still isolated except through those roots, whose outside degrees have uniformly bounded means. This uses the giant law for the exact sample in the conditioned good hole and independent early-late labels, not the unconditional full graph divided by a rare proposal probability.

Both supports at each root then give a cycle through it using outside paths. Joining along each planted path puts that path in the genuine giant core, and its endpoints have degree at least three; the internal path's vertex degrees there are exactly two by isolation. This proves lower probability $\beta_\theta^{2d}-o(1)$ for all the chains simultaneously. Let $\theta\uparrow1$ **after** taking the graph limit for each fixed $\theta$; $\beta_\theta\to\beta$. The upper argument gives the stated $\beta^{2d}$ limit. All errors are uniform on clean log-size planted packets, after fixing their trees and roles as in §2. No approximation to actual kernel pairing is assumed for these certificates.

## 4. Factorial moments, overlaps and the lattice limit

Let $Z_m$ be the number of nonloop chains of length exactly $k_r+m$. Consider fixed factorial orders at any finitely many nonnegative offsets, with total order $d$. First assume $r\mu_r^{k_r-1}$ stays bounded away from zero and infinity, so each of these distances is $\log r/(-\log\mu_r)+O(1)$. Disjoint-endpoint tuples use (4) and the joint $\beta^{2d}$ certification. Divide by $2^d$ to erase the orientation of each real nonloop edge. Use
$$
 \beta=y(1-\mu),\qquad
 \frac{\lambda^2(1-y)\beta^2}{2}
                       =\frac{\lambda y^2(1-\mu)^2\mu}{2}.
$$
The contribution is the product of the means in (1), to their respective factorial orders, plus $o(1)$. Replacing the constant prefactors by their versions at $\lambda_r$ changes this by $o(1)$, while all powers keep the actual $\mu_r$.

For overlaps use **actual distinct core chains**, not a factorial moment of unrestricted hypothetical proposals. Any such tuple with a shared endpoint has $p<2d$ distinct branch vertices, and deleting them still leaves $d$ distinct whole isolated trees. Their long distances exceed the fixed host mixing length, so each tree transfer entry is bounded by $C/n$ as in 3fe1b5e7 §4. Sum over the $p$ root labels at cost at most $n^p(C/n)^d$, after the exact site factor $O(r^p/n^p)$; the product of shape intensities is $O(r^d\mu_r^{\sum_i(\ell_i-2)})$. Every such overlap thus costs $O(r^{p-d}\mu_r^{\sum_i(\ell_i-2)})=O(r^{p-2d})=o(1)$, including parallel long edges. There are only finitely many root-overlap patterns for fixed $d$. A repeated kernel edge itself is excluded from a factorial count (or lies in different, disjoint, length-coordinate classes). Large outside trees cost superpolynomially little by the exact outside-sample bound and the polynomial number of marked configurations. Loops of extremal length are negligible by 0f6e1b31 (6), which has an $O(1)$ rather than $O(r)$ prefactor.

These factorial moments yield Poisson TV for each finite offset vector. With varying lattice positions, extract any subsequence along which $r\mu_r^{k_r-1}$ converges: a positive limit uses moment determinacy and discreteness, and a zero limit follows directly from the first-moment upper bounds for all exceedances. This proves the varying-mean approximation. Offsets above a large fixed $M$ cost at most $C r\mu_r^{k_r+M-2}+o(1)$ by the upper bound, hence can be removed with vanishing error as $M\to\infty$. The reference product has the same tight tail in the stated threshold window. This proves the TV statement on the whole countable offset vector, including the case of zero limiting intensity. Summing the means gives $a_r r\mu_r^{k_r-1}$, yielding the lattice no-exceedance probability (2). No large jump in $k_r$ can be treated as a continuous centering in this formula.

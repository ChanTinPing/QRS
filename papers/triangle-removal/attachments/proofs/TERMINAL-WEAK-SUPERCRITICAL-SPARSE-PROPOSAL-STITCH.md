# Sparse surplus proposals extend the whole-block comparison to the $1/4$ scale

**Proof candidate for independent audit.** Let $G$ be the genuine terminal triangle-removal graph, $D$ its mean degree, $p_G=D/(n-1)$, and $S$ an independent uniform exact $r$-vertex sample, uniformly relabelled by $[r]$. For each fixed $\eta>0$, uniformly over the indicated choices of $r$, the claimed window is
$$
 0\le \xi:=rD/n-1\le r^{-1/4-\eta}
 \quad\Longrightarrow\quad
 d_{\rm TV}\!\left(\mathcal L(G[S]\mid G),
        \mathcal L(G(r,p_G)\mid{\rm triangle\!-\!free})\right)
                      =o_{\mathbb P}(1).                         \tag{1}
$$
The reference uses the actual $p_G$. The improvement over the integrated-frontier comparison is a new coupling of sparse proposed marks, rather than a new estimate of the actual queue. Proposals are drawn before assigning any host labels. Only their private walks are followed. A proposal can bias the labels assigned in its own batch, but the collection of these batches is unlikely to hit any other proposed walk.

## 1. Integer lift and costs not involving the joint raw mark law

Use the deterministic good-host conditions of the [audited critical stitch](TERMINAL-CRITICAL-FULL-ADJACENCY-STITCH.md), in particular $D\asymp r$, $B=1+\max_{x\ne y}c'(x,y)\le r^\zeta$, relative degree variance $v\le r^{-1+\zeta}$, and polynomial normalized spectral mixing. Here $c'$ is the distinct-pair codegree with diagonal zero. The fixed exponent $\zeta$ can be chosen sufficiently small after $\eta$. Take
$$
 t_0=\lceil r^{19/25}\rceil,\quad K=\lfloor r^{39/50}\rfloor,\quad
 \bar\xi=r^{-1/4-\eta},\quad L=\lceil4r\bar\xi+r^{2/3}\log^2r\rceil .
$$
We have $L=o(t_0)$, $2t_0<K$, and $\bar\xi=o(t_0/r)$.

We recall the three inputs from the integrated-frontier proof that do not require its delayed conditioning bound. First, for the ordinary integer ER reference, truncate offspring at $b_0=\lceil\log^2r\rceil$ at superpolynomially small error. Its active count $a_i$ and restart count $J_K$ have, with probability $1-o(1)$, the bounds
$$
  a_i\le W_0=O(1+r\bar\xi^2+r^{1/3}\log^2r),\qquad
  a_i\le C r\log r/i\quad(i\ge L),\qquad
  J_K=O(\sqrt K\log r+K^2/r).                                 \tag{2}
$$
Indeed every offspring martingale interval sum is $O(\sqrt{\ell\log r}+\log r)$ at length $\ell$, simultaneously by the bounded exponential moment and a union bound. Before $2L$, the positive drift sum is $O(1+r\bar\xi^2)$; from time $L$, the drift on any interval ending at $i$ of length $\ell$ is at most $-c_0 i\ell/r$. Reflection bounds the first two quantities as in that proof; the regulator drift is $O(K\bar\xi+K^2/r+K W_0/r)=O(K^2/r)$. Consequently
$$
 r^{-2}\sum_{i<K}(i+1)a_i
       \le r^{o(1)}O(r\bar\xi^4+r^{-1/3}+K/r)=o(1).            \tag{3}
$$
Use the early bound up to $2L$ and the late bound afterwards. All three nonlogarithmic terms have polynomial slack.

Second, the audited fine integer lift applies with (2). The queue width and number of roots appear in the active-mass and forced-root terms $O(B(W_0+J_K))$, which fit the old $O(B^2K^2/r)$ budget since $W_0\le r^{1/2+o(1)}=o(K^2/r)$. The drift compares the reference count mean to $rD/n$, not one; its difference is $O((K+W_0)/r)$. The reverse stopped square budget has the same $B^4K^5/r^4=o(1)$ term. All fixed-count label domination and fresh-row arguments are unchanged. Thus we may first draw the whole ordinary integer forest $\mathcal F$, then assign actual host labels with the genuine conditional label-update rule, at total fine-history error $o(1)$. In what follows fix a truncated list on (2); its entire schedule and the abstract discovery indices are deterministic.

Third, the actual surplus indicators are compared to raw categorical marks by the same one-step construction as in the critical stitch. A possible mark $e=(i,b,y)$ is an edge from child rank $b$ in batch $i$ to the earlier active position $y$ different from the parent. Discard candidates with a shallow parent (depth $<s_0+1$), or with parent and earlier active position at genealogical distance at most a sufficiently large fixed $C_*$. Here $s_0$ is a fixed mixing length, so that for the host walk $P(x,z)=A_{xz}/d_x$, $P^\ell(x,z)/\pi(z)=1+O(r^{-10})$ uniformly for $\ell\ge s_0$, with $\pi(z)=d_z/(nD)$. The discarded shallow cost is $r^{o(1)}O(BJ_K/r)$, **not** $O(BJ_KW_0/r)$: when the parent is in a fixed initial generation of a component, the entire queue is in its own or the next generation, both of polylogarithmic size by the offspring cap. Close-genealogy positions cost $r^{o(1)}O(BK/r)$. These are negligible; in ordinary ER edges between same-batch siblings cost $O(Kb_0^2/r)=o(1)$, and in the host they are impossible.

For each retained candidate define $w_e=c'(X_i,Y)/D$, where $X_i,Y$ are its processing-parent and older-endpoint labels. Given the fine history, a raw mark picks $e$ with probability $w_e$, and picks no mark with the remaining probability. The original one-step coupling in the critical stitch produces this raw categorical state jointly with the whole genuine child-label batch. Its summed true-to-raw mismatch cost still tends to zero. For clarity, missing fresh common neighbors pay $r^{o(1)}O(B r^{-2}\sum_i(i+1)a_i)$ by the same three-mark bound (one separated singleton in a three-role stencil). The previous forced roots cannot block a retained common neighbor: components already processed have no sampled edge to a later component, and a current root's sampled neighbors were all discovered at its first batch, whereas the retained parent is deeper than one. Restoring denominators costs $r^{o(1)}O(B^2 r^{-2}\sum_i(i+1)a_i+BKW_0\sqrt v/r)$. The two-label and same-child multi-mark bounds fit $r^{o(1)}O(B^2 K W_0^2/r^2)$, which is $o(1)$ even with $W_0\le r^{1/2+o(1)}$. In these sums we use (3) and that $K=r^{0.78+o(1)}$. These comparisons first average over the unconditioned true label updates in the fixed integer list. We will now realize exactly the same raw and true-label joint law in a different way.

## 2. Sparse proposals, exact disintegration, and the conflict event

Independently over batches, draw a categorical proposal $Q_i$ before assigning **any** host labels: for each retained candidate $e$ in batch $i$, propose $e$ with probability $B/D$, and otherwise propose nothing. The total mass is at most $C B b_0a_i/r=o(1)$, so this is a probability kernel depending only on $\mathcal F$. Independently draw uniforms $U_i$ for acceptance. At batch $i$, after its parent and active labels are known, use these rules.

1. If there is no proposal, the raw mark is zero. If $Q_i=e$, set the raw mark to $e$ if $U_i\le c'(X_i,Y)/B$; otherwise set it to zero.
2. Draw the whole genuine child batch from the conditional distribution in the original one-step true/raw coupling, given its raw mark and the current fine past.

For each realized fine past in the unconditioned-proposal experiment, $Q_i,U_i$ are unused independent draws with their stated laws. The first rule assigns raw mass $(B/D)c'(X_i,Y)/B=w_e$ to $e$, and the second rule restores the original coupling **exactly**, on all raw states of positive probability. Thus the joint true-label and raw path law is identical after the full proposal table is averaged back. Sampling the table before revealing labels does not bias any initial root; roots continue to use their original uniform conditional kernel at every restart. Given a **fixed full table**, a proposal batch can alter its child distribution substantially, but a nonproposal batch uses the original coupling conditional on raw zero. If $\nu_i$ is its original child-vector law and $\nu_i^0$ this no-raw-mark law, then
$$
         d_{\rm TV}(\nu_i^0,\nu_i)
                 \le \sum_{e\text{ in batch }i}w_e
                 \le C B b_0a_i/r .                            \tag{4}
$$
Indeed $\nu_i$ is the mixture of its conditionals given raw zero and raw nonzero. This bound is uniform in prior labels, and concerns the entire child vector, not a law conditioned on any future successful test.

Each proposed candidate has two disjoint private paths ending at its parent and its older active endpoint, as in the critical stitch: if the parent has depth $d$, start both from their distinct ancestors at depth $d-s_0$. Their respective path lengths are $s_0$ and $s_0$ or $s_0+1$. The paths start before either endpoint birth, and the birth batches of their transition labels are strictly before the proposed batch. Within one proposed pair the two paths do not take transitions in the same batch, because their respective processing parents are distinct at each step.

Call a proposal table unsafe if a private path transition is in any proposal batch, or if two proposed paths require selected child transitions in the same batch. In particular the second condition forbids selecting several prescribed ranks of the same child vector, even if the ranks differ. For each fixed candidate, the number of other candidate positions that can create an unsafe pair with it is at most
$$
                              r^{o(1)} W_0 .                   \tag{5}
$$
To verify (5), a particular endpoint can be the parent of candidates at just its own batch, and it can be their older active endpoint during at most $W_0+O(b_0)$ batches, since FIFO never allows a later child to overtake it. The number of candidate roles for that endpoint is therefore $O(b_0(W_0+b_0))$. A given earlier batch can enter a private path only through one of its at most $b_0$ children; the possible endpoints involving that transition are among their descendants at fixed distance at most $s_0+1$, giving a polylogarithmic factor. Thus a fixed batch is a private-path transition batch for at most $r^{o(1)}W_0$ candidates. A mark candidate itself has only a fixed number of private transition batches, and each of those batches has at most $b_0W_0$ candidates. Count unsafe pairs via these two bounds and, for two paths sharing a transition batch, sum over the fixed number of transition batches of the first path. This covers both directions in which a proposed batch can affect a private path. Proposals in one batch are mutually exclusive; proposals at distinct batches occur jointly with probability exactly $(B/D)^2$. With at most $K b_0W_0$ candidate positions, the unsafe probability is at most
$$
              r^{o(1)}O(B^2 K W_0^2/r^2)=o(1).               \tag{6}
$$
No estimate on the probability of conditioning on a particular successful mark is used.

## 3. Interleaved bridges with independent hidden targets

Now fix a safe table. It deterministically specifies all selected path transitions and their ordering, with at most one selected child per batch, and no selected transition in a proposal batch. For every private path $P_j$, prepare a target $Z_j\sim\pi$, independently of all other targets and all $U_i$, conditional on this fixed table and integer history. Targets will be **hidden from the information used for the true label updates**. Only a currently required ideal path step is revealed. The following construction gives both the genuine child marginal at every step and genuinely independent reference targets.

When the known starting label of a path is first available, take its prescribed $Z_j$, unused until then, and choose an ideal final state $\widehat Z_j$ by the maximal coupling of $\pi$ and $P^\ell(x,\cdot)$, where $x$ is the actual starting label and $\ell$ the fixed path length. Use new randomness, then choose an ordinary $P$-bridge from $x$ to $\widehat Z_j$. Keep all this plan hidden except for its initial label. The ideal path after forgetting its target is exactly the ordinary $P$-walk from $x$; the chance of $\widehat Z_j\ne Z_j$, averaged over its fresh target and private plan given its start and the information revealed at inception, is $O(r^{-10})$. An unused path target never participates in an earlier step, root, proposal acceptance or start of another path. Its conditional distribution at inception is therefore still $\pi$.

For the stepwise coupling, the information includes the fixed table and integer list, all true labels and actual acceptance decisions to date, and the already revealed steps of all ideal paths. It does not include the ideal endpoints until revealed by walking, the targets, future uniforms or the unexposed ideal steps. Given this information, active ideal path continuations have their ordinary Markov laws and are conditionally independent after forgetting the hidden targets. This assertion follows by induction. Initiating a path uses its fresh independent target and coins and a starting label now determined by the information, so adds an independent ordinary continuation. At a selected step, reveal just the next ideal state from the corresponding plan. Conditional on the just revealed state, its own remaining ideal tail is a Markov continuation, with all other tails unchanged. Every true update related to that step uses a conditional kernel depending only on the revealed history and the just revealed state; its added randomness cannot leak information about hidden continuations. At propagation of nonselected labels or acceptance in a proposal batch, use only true labels from the past and fresh coins. Acceptances read $U_i$ only at that batch and do not read field variables from hidden ideal plans. This verifies the induction even when intervals of different private paths overlap in processing time, or a later path starts at a label selected earlier. An alternative implementation stores separate latent seeds for all paths and exposes only the required step, with the same revealed filtration.

At a selected rank in nonproposal batch $u$, just before revealing its ideal next step, the intended true rank law is the marginal of $\nu_u^0$ from (4). If its own path has matched so far, its current parent has the ideal starting state. The rank's original law under $\nu_u$ is uniform among the fresh neighbors of this parent. It is within $O(B(u+1)/D)$ in TV of the usual $P$-step: the previously exposed rows and the forced roots remove at most $C B(u+1)$ of its $d_x\asymp D$ neighbors. Thus the intended true rank marginal and the ideal next-state law have TV distance at most
$$
                   C B(u+1+b_0 a_u)/r .                        \tag{7}
$$
Reveal an ideal next state and draw the real selected child by disintegrating a maximal coupling of these two marginals, conditional on the revealed history; generate all other ranks from their conditional law under $\nu_u^0$ given the actual selected rank. This gives the whole intended child-vector law conditional on the history **before** that ideal step is revealed. If the path already mismatched, use the same marginal-preserving procedure with the actual two distinct starting states, with no error claim. There is only one selected rank per batch on a safe table. In a proposal batch or a nonproposal batch without a selected rank, use the original construction of §2 directly. This realizes its fixed-table genuine/raw law exactly; disintegrating against ideal steps has not modified the true law.

There is no assertion that the ideal *endpoint states* $\widehat Z_j$ themselves are independent when their starting labels are adaptive. The independent comparison uses only the prescribed target variables $Z_j$, and the tiny coupling failure for each entire path was obtained at its inception. There are at most $2K$ paths, so their endpoint-target mismatch probability is $o(1)$. If all selected steps and all target couplings match, every raw acceptance equals the reference acceptance defined by the same $U_i$ and by the two $Z_j$'s of its own proposal. Since the targets and uniforms are independent given the fixed table, this is a genuine product comparison conditional on that table.

It remains to sum (7) over the selected paths. For a candidate in batch $i$, a path transition has index $u<i$. In (2) one always has $a_u\le u b_0+b_0$, even without the tight queue cap, so (7) is at most $r^{o(1)}CB(i+1)/r$ at its fixed number of transitions. The union bound, conditional on a safe table and then averaged over all tables using the unconditional proposal probabilities, costs altogether
$$
         r^{o(1)}O\!\left(B^2 r^{-2}
                          \sum_{i<K}(i+1)a_i\right)=o(1)       \tag{8}
$$
by (3). The bound holds at histories in which the given path has not yet mismatched, so the union over first mismatches is valid without conditioning on their future success.

For every table, safe or not, define the independent-target reference rule just described. Its conditional law is product over the proposed positions with acceptance probability $\mathbb E_{\pi\otimes\pi}c'/B$. On unsafe tables the comparison pays at most their probability (6); on safe tables pay (8) and the target-endpoint failures. After averaging the proposal table, the reference is the independent batch-categorical product with per-position mass $\mathbb E_{\pi\otimes\pi}c'/D$. The mass equals $p_G+O((\sqrt v+1/r)/r)$ by the codegree row sums and the invariant measure comparison. Summing absolute errors over the $O(Kb_0W_0)$ candidates costs $o(1)$. The same-batch Bernoulli correction costs $O(Kb_0^2W_0^2/r^2)=o(1)$, and discarded positions were already paid. This proves joint TV of the complete integer record and the exact surplus positions to ordinary ER, not just a bound on surplus counts.

## 4. Empty cut and full adjacency

The ordinary queue has an empty time $\tau\in[t_0,2t_0]$ with probability $1-o(1)$. If it did not, no restart could compensate the cumulative drift in that interval, of magnitude at least $c t_0^2/r$, which dominates $W_0+\sqrt K\log r$ by (2). Transfer this success and the full stopped prefix by the integer and exact mark comparisons. On the genuine side the late fine conditional hole is as in the audited critical remainder. Its processed proportion is $\alpha=\tau/r\asymp r^{-6/25}$, and $\xi=o(\alpha)$. The unchanged uniform processed-set Gram and spectral compression give residual variance $o(\alpha^2)$ and $1-q\Lambda_U\sim\alpha$, as $1-(r-\tau)p_G=\alpha-\xi(1-\alpha)+O(1/n)$. The relative cyclic absence, attachment and conditional forest estimates therefore hold with the same late gap and original complete-sample holes. None depends on width before the cut once $P$ is fixed.

On the direct side, the component of a named planted triangle is tight in the iterated sense used in the previous moving-window extension: first take fixed progeny truncation and let $r\to\infty$ with $r p_G\to1$, obtaining three critical Poisson families, then increase the truncation. Its chance to be encountered by the first $J_K=o(r)$ uniform component roots is $o(1)$ after summing over the bounded expected number of triangles. The unqueried graph after a successful empty cut is independent ordinary ER with $r-\tau$ vertices, so its triangle-free probability tends uniformly to $e^{-1/6}>0$. Conditioning on the full direct triangle veto thus changes the stopped observed prefix by $o(1)$ and gives the same conditional remaining kernel as the genuine comparison, $G(r-\tau,p_G)\mid{\rm TF}$. Compose these two comparisons and assign a common final uniform $[r]$ labelling to obtain (1).

The new restriction $r\bar\xi^4=o(1)$ comes from summing the actual fresh-neighbor and private-label coupling costs over the early frontier. It is distinct from the former recent-information charge $r^2\bar\xi^7$, which did not distinguish the many temporally nearby proposals from the few that actually share a selected batch.

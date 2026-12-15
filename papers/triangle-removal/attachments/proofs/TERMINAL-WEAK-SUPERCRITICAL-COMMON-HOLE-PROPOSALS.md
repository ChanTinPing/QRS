# Common old holes for sparse surplus proposals

**Proof candidate for independent audit.** Sections 1–2 give the stationary identity and a random-hole coupling lemma independently of the precise scaling. Sections 3–4 give their proposed application to complete weakly supercritical adjacency.

Write $G$ for the genuine terminal triangle-removal graph, $A$ for its adjacency matrix, $D$ for its mean degree, $p_G=D/(n-1)$, and $\xi=rD/n-1$. Let
$$
      v=n^{-1}\sum_{x}(d_x/D-1)^2,\qquad
      \omega=D^{-1}\|A-(D/n){\bf1}{\bf1}^{\mathsf T}\|_{\rm op}.
$$
Use the good host conditions of the [sparse-proposal stitch](TERMINAL-WEAK-SUPERCRITICAL-SPARSE-PROPOSAL-STITCH.md), including $v\le r^{-1+\zeta}$, $B=1+\max c'\le r^\zeta$ for arbitrarily small fixed $\zeta>0$, and the polynomial spectral mixing and rank-one norm bounds stated in the independently reviewed true critical remainder, §1 (2). If the good event has $\omega\le r^{-b}$ for a fixed $b>0$, the candidate extension is
$$
 a>\max\{1/5,(1-b)/4\},\quad 0\le\xi\le r^{-a}
 \quad\Longrightarrow\quad
 d_{\rm TV}\bigl(\mathcal L(G[S]\mid G),
                 \mathcal L(G(r,p_G)\mid{\rm TF})\bigr)
                  =o_{\mathbb P}(1),                          \tag{1}
$$
with the usual independent uniform labelling of the exact uniform sample $S$. A positive, not numerically optimized, $b$ suffices to cross $1/4$. The spectral input can equivalently be stated as $\lambda_\perp(A)/D$ having a fixed polynomial bound, together with the original $v$ bound: the positive Perron direction differs from the uniform direction by $O(\sqrt v)$ in normalized $\ell^2$, so decreasing $b$ gives the displayed rank-one norm bound. No assertion about nominal density is made.

## 1. The exact stationary rate in a single hole

Let $H=G[U]$ be any induced host with $N=|U|\asymp n$, mean degree $d\asymp D$, and all degrees comparable to $d$. Write $g_x=d_x(H)/d-1$, $w=N^{-1}\|g\|_2^2$, and use the stationary measure $\pi_U(x)=d_x(H)/(Nd)$. With $c'_U$ the codegree in $H$, with diagonal set to zero, define
$$
             m(U)=\mathbb E_{\pi_U\otimes\pi_U}
                           \frac{c'_U(X,Y)}{d_X(H)}.
$$
Then exactly
$$
       m(U)=\frac dN\left(1+2w+
                   \frac{g^{\mathsf T}A_H g}{Nd}
                   -\frac{1+w}{d}\right).                   \tag{2}
$$
Indeed $\sum_x c'_U(x,y)=(A_H{\bf d})_y-d_y$, with ${\bf d}=d({\bf1}+g)$, so $m(U)=({\bf d}^{\mathsf T}A_H{\bf d}-\|{\bf d}\|^2)/(N^2d^2)$. Expand using $\sum g_x=0$ and ${\bf1}^{\mathsf T}A_Hg=Ndw$. Since $\|A_H\|_{\rm op}\le\Delta_H=O(d)$, the error relative to $d/N$ is $O(w+1/d)$, not $O(\sqrt w)$. The denominator is the degree of the parent endpoint itself, not a common deterministic replacement.

Take $\alpha=1-N/n$. Without randomness, for any such hole
$$
 \frac{|d/N-p_G|}{p_G}
         \le C(\sqrt{\alpha v}+\omega\alpha+1/n),\qquad
 w\le C(v+\omega^2\alpha).                                   \tag{3}
$$
For the density, put $M=A-(D/n){\bf1}{\bf1}^{\mathsf T}$, $T=V(G)\setminus U$, and note
${\bf1}_U^{\mathsf T}M{\bf1}_U=-2{\bf1}_T^{\mathsf T}M{\bf1}+{\bf1}_T^{\mathsf T}M{\bf1}_T$, with ${\bf1}^{\mathsf T}M{\bf1}=0$ and $\|M{\bf1}\|^2=D^2 n v$. Divide by $N^2$. The vertex degree in the hole differs from $(D/n)N$ by $(M{\bf1})_x-(M{\bf1}_T)_x$; its normalized squared average bounds the variance about the hole mean, yielding the other inequality. This proof is uniform in the choice of $U$. In a fine BFS hole after at most $i$ processed rows and forced labels, $T$ has $O((i+1)D)$ sites and a remaining site's degree loss is $O(B(i+1))$; thus $\alpha\le C(i+1)/r$ and the required degree bounds hold through $i\le K=o(r/B)$.

The normalized random-walk matrix of $H$ is similar to $\mathrm{diag}({\bf d})^{-1/2}A_H\mathrm{diag}({\bf d})^{-1/2}$, which differs from a rank-one matrix by norm $O(\omega)$. The normalized nonprincipal eigenvalues are therefore $O(\omega)$. Since $\pi_U(x)\asymp1/N$, a fixed power (large in terms of $b$) mixes entrywise to relative error $O(r^{-10})$, uniformly in the holes just described. This permits two different external starts: take one step from each specified start to its uniformly chosen neighbors lying in $U$, then a sufficient fixed number of steps of $P_U$ on $H$. The starting laws after the first steps can be completely different. Different lengths by one step do not change the common target $\pi_U$. Equation (2) applies to the two independent target draws, not to walks at their distinct starts.

## 2. Coupling lemma: local fresh rules in a random common hole

Fix a feasible abstract ordered BFS count list and, independently of all host labels, a table of proposed surplus positions as in the sparse-proposal stitch. Keep a table only if each of its two fixed private paths per proposal can be assigned in chronological order with no two selected child transitions in one batch and no selected transition in a proposal batch. The two paths of a given proposal start from two already known labels at one common earlier generation cut; this cut, like the paths, is fixed by the abstract list. Allow a distinct base hole $U_e$ for each proposal $e$, determined by the true fine history at its initiating cut. Along either private path, use the walk which takes its first step to a neighbor in $U_e$ of the known start, then uses $P_{U_e}$. Suppose the first-step neighbor pool is nonempty and that these ideal endpoint laws are within $\epsilon_{\rm mix}$ of $\pi_{U_e}$ uniformly over the available starts. The applications below have $\epsilon_{\rm mix}=O(r^{-10})$.

Let each proposal have probability $\rho$ per candidate, and suppose that given a fixed table the actual raw rule uses acceptance uniform $\Theta_e$ with threshold $u_e/\rho$ at the proposal batch. Here $u_e$ is the true-history predictable raw rate. Use a child-label kernel disintegrated given the raw outcome; assume in nonproposal batches its total variation distance to the original child-vector kernel is at most the sum of actual raw nonzero rates, as established in the earlier sparse-proposal stitch. Fix a base comparison rate $f_{U_e}(X,Y)$, in $[0,\rho]$, evaluated at the same two actual endpoint labels $X,Y$. Suppose the plausible TV step costs for the selected true child ranks, against the ideal base-hole walk given that their own paths still match, sum to $E_{\rm step}$. Then the raw mark law on the fixed table can be compared as follows:
- pay $E_{\rm step}$ and $\epsilon_{\rm mix}$ per private path;
- pay the expected differences of actual and base thresholds $|u_e-f_{U_e}(X,Y)|/\rho$ at the proposed positions;
- conditional on each initiating history, the reference acceptances have means
$$
    \overline f(U_e)/\rho,\qquad
     \overline f(U_e)=\mathbb E_{\pi_{U_e}\otimes\pi_{U_e}} f_{U_e}(X,Y).
                                                                 \tag{4}
$$
More precisely, for a deterministic desired reference rate $q_e\in[0,\rho]$, the remaining TV is bounded by the sum of expected errors
$\sum_e \mathbb E|\overline f(U_e)-q_e|/\rho$.
Here expectations in the lemma are conditional on the initially fixed table; they may subsequently be averaged over it. Using an upper bound before averaging avoids conditioning an unconditional failure bound on an individual table.

**Hidden path construction.** At the common cut of a proposed pair both starting labels and $U_e$ are known. For each of its two paths, use a fresh independent seed to sample its stationary target with law $\pi_{U_e}$. Couple the whole ideal-walk endpoint to this target with failure at most $\epsilon_{\rm mix}$, and privately generate the conditional Markov bridge. At a selected batch, reveal only the next ideal step. Past true updates use no unrevealed seed. Conditional on the fixed table and the revealed true/ideal history, the ideal continuations have their ordinary Markov laws for their respective, already-chosen holes. This is an induction: at initiation the new two plans have the independent ideal laws conditional on the available starts and hole, after integrating the fresh seeds; at a transition only the next step of one plan is revealed; and the newly drawn true labels use the revealed history and this step, with fresh coupling randomness, not any hidden continuation. Thus observing the new true labels conveys no additional information about future ideal steps given the revealed steps. For a selected true child, disintegrate a maximal coupling of its marginal and the ideal next step, and then sample the other ranks from their exact conditional distribution given that child. This preserves the whole true vector law after marginalizing the freshly revealed ideal step. Because the table is safe, the involved child vector is a nonproposal vector, and the procedure applies to only one selected rank in the batch. At unselected or proposal batches the true kernel is unmodified, and in particular the true raw decision uses $\Theta_e$ only at its own batch, never the hidden targets. This preserves the intended fixed-table law. If the seeds of a pair and $\Theta_e$ are sampled before any labels, they are used only at their specified activation times; the same induction holds.

**Reference initiating filtration.** For the comparison alone, order proposals by their common initiating cut (breaking simultaneous ties deterministically). At each cut first record the true fine history up to that cut. Enlarge it by the stationary seeds and the acceptance uniforms of all previously *initiated* proposed pairs, even if their actual acceptance times are still in the future. This is an analysis filtration, not the filtration used for the true label updates. The current hole is measurable there. The two stationary seeds of the current pair and its $\Theta_e$ have not influenced the true history up to this cut, and are independent of all seeds previously included in this filtration: any actual use of an acceptance uniform is after its own initiating cut, and all ideal path steps before the present cut use only previously initiated seeds. If several pairs share the cut, no true label update intervenes there. It follows that the two seed-generated targets of this pair are conditionally independent $\pi_{U_e}$ draws, and its independent $\Theta_e$ gives (4) for the event
$$
                    \Theta_e\le f_{U_e}(Z_1,Z_2)/\rho.
$$
Reveal these seeds and uniform in the analysis filtration, and proceed to the next cut. Thus (4) is a predictable conditional probability in the *initiation order*. It is unnecessary, and generally unwarranted, to assert such a fresh conditional sampling law at the actual acceptance time. The reference record can be compared in initiation order to independent Bernoulli($q_e/\rho$) by telescoping conditional kernels (or sequential maximal coupling), with exactly the stated mean-error cost. Both index orders are fixed given the table, so the result also compares the exact proposal marks ordered by their processing batch.

On the event of all path and endpoint matches, every actual threshold comparison uses the same two labels as the reference, apart from replacing $u_e$ by $f_{U_e}$, so the remaining mismatch is bounded by their threshold differences. In this estimate $\Theta_e$ is fresh relative to the actual fine past of its own batch: the original actual law does not use it early. One does not condition this threshold-error estimate on the future event of all bridge matches; the event of interest is a subset of the unrestricted interval event for $\Theta_e$. This completes the coupling lemma, including preservation of the actual joint child-label path and handling of a random adapted hole.

## 3. Application to the exact fresh rate and budget

Take any fixed $a>\max\{1/5,(1-b)/4\}$, put $\bar\xi=r^{-a}$, and choose
$$
  \max\{3/4,1-a\}<\kappa<\gamma<4/5,\qquad
  t_0=\lceil r^\kappa\rceil,\quad K=\lfloor r^\gamma\rfloor,\quad
  L=\lceil4r\bar\xi+r^{2/3}\log^2r\rceil .
$$
The reference integer list, conditional lift, and early/late queue bounds of the two preceding moving-window proofs apply:
$$
  a_i\le W_0=O(r\bar\xi^2+r^{1/3}\log^2r+1),\qquad
  a_i\le C r\log r/i\quad(i\ge L),\qquad J_K=O(K^2/r).
$$
In fact $L=o(t_0)$, $W_0=o(K^2/r)$, and $\bar\xi=o(K/r)$. These are the only new width, root and parameter entries in the reverse integer KL, whose largest power remains $B^4K^5/r^4=o(1)$. Fix a good truncated list. Define $\mathcal W_i=W_0$ for $i\le2L$, and $\mathcal W_i=C r\log r/i$ for $i>2L$, with constants large enough. The common initiating cut for a retained candidate at batch $i$ is the end of processing the generation immediately preceding the two distinct private ancestors. Take the two path lengths $s_0+1$ and $s_0+1$ or $s_0+2$, with $s_0$ large enough for the entrywise hole mixing of §1. All intervening batches up to $i$ lie in the same component and there are $O(\mathcal W_i)$ of them. This is the fixed-generation time-width bound of the integrated-frontier proof, using the actual late width also for $L\le j\le2L$ when a past window crosses $2L$. The paths' starts are known labels at their common cut, thus possibly outside its fresh-vertex set, but their endpoints are born later, and hence lie in its base hole $U_e$. All first-step neighbor pools are of size $D(1-o(1))$ by the previous rows' codegree bound (the start is not processed yet at its initiating cut).

Let $U_i$ denote the actual unknown vertex set before the batch; $m_i=|N_G(X_i)\cap U_i|$. For this proof the raw mass is **the exact fresh** marginal
$$
            u_e=c'_{U_i}(X_i,Y)/m_i, \qquad
            f_{U_e}(X,Y)=c'_{U_e}(X,Y)/d_X(G[U_e]),
                                                                 \tag{5}
$$
with the notation $c'_U(x,y)$ meaning common neighbors inside $U$ for distinct endpoints, and zero if the endpoints coincide. The first expression is meaningful even though $X_i,Y$ are already known and outside $U_i$; the second is evaluated at endpoints in $U_e$. In each fine state, form the raw categorical coupling with these exact individual marginals. The one-step TV error from actual marks is now only the probability and excess count of multiple genuine marks, not a restoration of old lost neighbors. Purely shallow or very close genealogical positions are discarded as in the sparse-proposal stitch, with costs $r^{o(1)}O(B(J_K+K)/r)$, and sibling edges cost $r^{o(1)}O(K/r)$ on the direct side. The same-child multiple hits use the three-mark positive domination with a separated singleton; different-child hits use ordered drawing without replacement. They cost altogether $r^{o(1)}O(B^2 r^{-2}\sum_i \mathcal W_i^2)$. Set $\rho=2B/D$, which dominates both rates in (5), and take independent proposals per batch with this probability per candidate. Its total in a batch is $o(1)$. Accepting each proposal with threshold $u_e/\rho$ and then disintegrating the raw coupling reproduces the original joint actual/raw law exactly when the table is averaged. At nonproposal batches the conditional vector perturbation is at most the raw total mass. For any fixed table the true augmented conditional law constructed in §2 has this marginal. In particular, when computing expectations of summands involving actual labels before a proposal, the conditional distribution given the full table depends only on its earlier entries. No particular table is needed for that property, even if it is unsafe.

The proposal-table conflict cost remains $r^{o(1)}O(B^2KW_0^2/r^2)$ by the same finite-depth role count as in the sparse-proposal proof; $\gamma<4/5<4a$ controls its supercritical contribution. There are $O(1)$ transitions per proposed position. At each of those, the difference between the active fresh pool and $U_e$, in neighbors of the walking parent, is $O(B\mathcal W_i)$: only rows in the common-cut window were subsequently queried, all with processing labels distinct from this parent. The window is inside the component, so it has no forced roots. This applies to the first step from an external start as well. The tilt from the nonproposal law is at most $r^{o(1)}O(B\mathcal W_i/r)$, using the local width of the selected step's batch. Sum per-proposal step mismatch and average over proposals as in §2. This costs $r^{o(1)}O(B^2 r^{-2}\sum_i\mathcal W_i^2)$, and the fixed-length endpoint mixing failures are negligible.

For the threshold replacement in (5), the denominator changes by $O(B\mathcal W_i)$ and the changed common-neighbor numerator is at most
$\sum_{Z}c_3(X_i,Y,Z)$ over processing rows since the common cut. The positions $X_i,Y,Z$ are distinct. The retained large genealogical distance between $X_i,Y$ guarantees at least two short stencil pieces among the three marked roles, hence a separated singleton that can be averaged at cost $CB/r$ in expectation. This is the original fixed-count unconditional label domination; it is used **after averaging the proposal table**, not under a fixed successful acceptance. Because the proposal at $i$ is independent of earlier actual label history conditional on the integer list (each fixed table has the intended chronological true marginal), $\rho$ cancels the division in the threshold error of §2. Summing errors over candidates thus gives $r^{o(1)}O(B^2 r^{-2}\sum_i\mathcal W_i^2)$ once more. The common local fee in this paragraph and the previous one is
$$
 r^{-2}\sum_{i<K}\mathcal W_i^2
       \le r^{o(1)}O(r\bar\xi^5+r^{-2/3})=o(1),               \tag{6}
$$
using $L W_0^2$ early and $\sum_{i>2L}i^{-2}=O(L^{-1})$ late. This has strict room for small powers of $B$. Unsafe tables are paid by their probability and the fixed-table reference can be declared independent there.

For the initiating-filtration reference, (2) applies to $f_{U_e}$ with $\overline f(U_e)=m(U_e)$. Use $q_e=p_G$ in the lemma. With $\alpha_e=1-|U_e|/n\le C(i+1)/r$, (2)–(3) give
$$
 \frac{|m(U_e)-p_G|}{p_G}
  \le C\!\left(\sqrt{\alpha_e v}+
           (\omega+\omega^2)\alpha_e+v+1/r\right).
$$
Averaging the proposal cost again cancels $\rho$. The dominant term is
$$
 r^{o(1)}O\!\left(\omega r^{-2}\sum_{i<K}(i+1)a_i\right)
      \le r^{o(1)}O\!\left(\omega(r\bar\xi^4+K/r+r^{-1/3})\right)
                        =o(1)                               \tag{7}
$$
since $1-4a-b<0$. For the square-root term use $\alpha_e\le CK/r$ and $K W_0/r$ as an upper bound for the number of positions times $p_G$, up to logarithms. The product $(K W_0/r)\sqrt{(K/r)v}$ has a strict negative power at every displayed $\gamma,a$ (even the limiting $\gamma=4/5,a=1/5$ gives exponent $-1/5$ before $\zeta$). The $v+1/r$ term is smaller. This identifies the one place where a quantitative original spectral rate, rather than mere convergence, determines the pushed window. After averaging table and product acceptances the independent candidate mass is $p_G$; the replacement of batch-categorical marks by ordinary independent Bernoulli marks costs $O(r^{o(1)}K W_0^2/r^2)=o(1)$.

## 4. Closing the block

Equations (6)–(7) and the conflict and multiple-mark budgets compare the entire true integer and positional surplus record to ordinary ER through $K$. As in the previous moving extension, $\bar\xi=o(t_0/r)$ gives negative drift of order $t_0/r$ on $[t_0,2t_0]$. Its total exceeds $W_0+\sqrt K\log r$ since $\kappa>1-a$ and $\kappa>3/4$; thus there is a genuine empty cut there by the integer comparison. At that cut the actual remainder has subcritical margin of order $t_0/r$, since $1-(r-\tau)p_G=\tau/r-\xi(1-\tau/r)+O(1/n)$, and the audited fine-hole spectral compression gives only $o(t_0/r)$ correction. Its variance and conditional forest comparison are exactly those in the original late-empty-queue remainder (the original complete-sample holes are used there and $\kappa>3/4$ pays the forest size cap). The direct planted-triangle component argument still uses only $r p_G\to1$ and $J_K=o(r)$, so conditioning on the full direct triangle veto changes the exact prefix by $o(1)$ and selects the same conditional remaining kernel. Composition gives (1).

The random-hole lemma and (2) are separate from the full-block application. Their main gains are to pay path loss only over a fixed number of **local generations**, and to assess the stationary mismatch in the order in which those holes are selected, with no extra $\sqrt w$ loss. No claim is made about crossing the restrictions $a>1/5$ of the present integer and local-width budgets, or $4a>1-b$ of the present hole-density bound.

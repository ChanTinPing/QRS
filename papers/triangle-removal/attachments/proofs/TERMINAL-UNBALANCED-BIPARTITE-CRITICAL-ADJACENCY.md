# JSP-000960 — Complete visible adjacency at an unbalanced bipartite critical point

**New extension for independent review.** Let $G$ be the terminal triangle-removal host, $D=2e(G)/n$, and $b=D/(n-1)$. Reveal every cross edge of two disjoint uniform ordered classes of sizes $\ell_A,\ell_B$. Put
$$
 \ell=\sqrt{\ell_A\ell_B},\qquad R=\ell^{1/3},\qquad
    \frac{\ell_A}{\ell_B}\in[c_-,c_+],\qquad
               |\ell b-1|\le L/R,                             \tag{1}
$$
for fixed $0<c_-\le c_+<\infty$ and $L<\infty$. Uniformly over these host-measurable sizes, the **full labelled visible adjacency** has conditional TV $o_{\mathbb P}(1)$ from $G_{\ell_A,\ell_B}(b)$. Thus a fixed ratio unequal to one is allowed; the critical quantity is the geometric mean of the sides times the actual host density, not either side size alone. The theorem does not allow ratios diverging with $n$, comparison of any same-side edges, or an arbitrary replacement of $b$ by a nominal density.

This extends the independently audited balanced late-prefix lift and [full late remainder](TERMINAL-BIPARTITE-CRITICAL-FULL-ADJACENCY.md). The main new points are the correct **two-color Perron queue weights**, the resulting unequal processed-color proportion at late times, and the fact that the first-order late deficit in the residual geometric-mean activity is again $\tau/(2\ell)$, not an average of the two raw row degrees.

## 1. Use the two-type Perron queue, not the raw queue increments

Use the same uniform-undiscovered restart and random within-batch offspring order. Work first in ordinary independent bipartite $G_{\ell_A,\ell_B}(b)$. Let $t_i(k)$ and $u_i(k)$ be the numbers of processed and discovered positions of color $i$ after $k$ scans. Before a batch whose parent is of color $i$ the offspring mean is $b(\ell_{\bar i}-u_{\bar i})$ using the pre-scan discovered count in the child's pool; a just-inserted root does not change that opposite count. Write $\beta_i=b\ell_{\bar i}$. The unexhausted mean matrix has entries $\beta_i$ from $i$ to $\bar i$, radius $\rho_0=b\ell$, and positive right vector
$$
                \psi_A=\sqrt{\ell_B/\ell},\qquad
                \psi_B=\sqrt{\ell_A/\ell}.
$$
In particular $\beta_i\psi_{\bar i}=\rho_0\psi_i$, with all weights bounded above/below under (1). Use the queue weight that sums $\psi_i$ over its active vertices. At a parent of color $i$, its conditional parent-batch drift, excluding root insertion, is
$$
               (\rho_0-1)\psi_i-b\,u_{\bar i}\psi_{\bar i}.     \tag{2}
$$
The accumulated weights of inserted roots track the negative running minimum of the accumulated parent increments, with overshoot at most $\max_i\psi_i$. This elementary bounded-root-weight reflection (inspect the last root insertion, made only when weight was zero) also bounds the number of starts since the weights are bounded below. The centered weighted increments have uniformly bounded conditional exponential moments at bounded parameters: each is a bounded constant times its centered binomial count given its parent type, and the root selector can be averaged before the next martingale step.

Let $K=\lfloor\ell^\gamma\rfloor$ with fixed $2/3<\gamma<4/5$. From the positive upper drift $O(R^{-1})$, the weighted queue has crude maximal width $O_{\mathbb P}(\sqrt{K\log\ell}+K/R)$. Hence discoveries up to $K$ are $O_{\mathbb P}(K)$; on this cap (2) has absolute drift $O(R^{-1}+K/\ell)$. It follows that the number of starts up to $K$ is $O_{\mathbb P}(\sqrt{K\log\ell}+K^2/\ell)$. Now at every time,
$$
 u_{\bar i}(k)=J_{\bar i}(k)+\sum_{\substack{j\le k\\
                                       {\rm parent\ of\ color}\ i}} X_j .
$$
Here $J_{\bar i}(k)$ counts roots of color $\bar i$; the conditional mean of $X_j-\beta_i$ is $-b u_{\bar i}$. The corresponding color-restricted martingale has the same exponential estimates, since the parent color is known before each batch, even when newly restarted. Thus, uniformly in $k\le K$,
$$
 u_{\bar i}(k)=\beta_i t_i(k)+O_{\mathbb P}
                   \big(\sqrt{K\log\ell}+K^2/\ell\big).
                                                               \tag{3}
$$
As $u_i-t_i$ is bounded by the unweighted queue, (3) implies
$$
 t_A(k)=\frac{k}{1+\beta_A}+o_{\mathbb P}(R^2),\qquad
 t_B(k)=\frac{\beta_A k}{1+\beta_A}+o_{\mathbb P}(R^2),            \tag{4}
$$
also with $u$ in place of $t$. All crude errors have exponent less than $2/3$. This is a fixed positive proportion of both colors, **not** $k/2$ when the sides differ at leading order.

Equations (2) and (4) show that positive drift can occur only before $C R^2$ on a good abstract event, and its total positive variation is $O(R)$; the constant can be fixed uniformly for (1). Reflection now gives the same late caps as in 5bf40062:
$$
 W=C\sqrt K\log\ell,\qquad
 J_*=C(\sqrt K\log\ell+K^2/\ell)
                                                               \tag{5}
$$
for width and starts, with probability $1-o(1)$. The same estimates hold after imposing the superpolynomially likely offspring cap $b_0=\lceil\log^2\ell\rceil$.

## 2. Fine lift and exact surplus through a late empty queue

The deterministic host assumptions in 5bf40062 are unchanged, since (1) implies $\ell\asymp\sqrt n$. The disjoint-to-product **prefix coupling** still holds exactly: draw the hypergeometric overlap of independent sizes $\ell_A,\ell_B$, of mean $\ell_A\ell_B/n=O(1)$. Starting from the genuine disjoint sample, replace that many uniform B positions by uniform A labels. The bound that an edit affects discovered B positions or a tested A parent is still $O(K\log^4\ell/\ell)$, using $\ell_A,\ell_B\asymp\ell$, the overlap cap, and the original total sample-degree cap. Thus, only for the fine prefix, can one use independent exact pools. At a root the abstract color selector uses the remaining undiscovered counts, then the fine selector forces a uniform unknown label in that chosen pool. Every discovered list uses its own opposite pool. Conditional on the full prescribed abstract count/color list, the fine lift still uses uniform fresh neighbors, ordered without replacement. This retains the very same bounded short-piece positive domination on the **underlying host walk**, because every desired child (or later assigned sibling) has conditional kernel dominated by a constant times $P_G(x,y)=A_{xy}/d_x$, and each forced root label has density $\le C/n$ in its chosen pool. This also retains the five-role positive bound for the squared pair overcount: charged parents in any one batch are of the same color, hence have distinct actual host labels even when independent pools allow different-color copies to coincide elsewhere.

There is one important change to the signed Poisson equation. Write $p_i=\ell_i/n$, $p=\sqrt{p_Ap_B}=\ell/n$, and use the weighted color operator
$$
 {\cal L}=\begin{pmatrix}0&p_B A_G\\p_A A_G&0\end{pmatrix}.
$$
It is similar, by $\operatorname{diag}(\sqrt{p_A}I,\sqrt{p_B}I)$, to the doubled symmetric operator with off-diagonal block $pA_G$. Its principal signed modes have eigenvalues $\pm p\Lambda$, and right vectors $(\psi_A\phi,\pm\psi_B\phi)$. The rescaled source test supported on a single color with entry $c'(\cdot,y)-\alpha_y\phi$, $\alpha_y=(\Lambda^2-d_y)\phi(y)/n$ and $n^{-1}\|\phi\|_2^2=1$, is orthogonal to both principal modes **in the symmetric coordinates**. Since the similarity has bounded condition number, the same bounded fixed-power resolvent on the two-mode complement gives a solution of sup norm $O(B)$, $B=1+\max c'$. This is not inversion at either principal eigenvalue. Errors in using the actual lifted offspring mass instead of ${\cal L}$ are the same: for a type $a$ parent, $\lambda^{\rm lift}=b(\ell_{\bar a}-u_{\bar a})=p_{\bar a}D+O(K/\ell)$, and the fresh-row loss costs $O(BK)$. Relative to ${\cal L}$, the single-step tested drift error is $O(B(|g_x|+BK/\ell))$, with $g_x=d_x/D-1$. Consequently the uniform signed same-color prefix bound, the visited-degree and Perron $L^2$ budgets, and the three-neighbor overcount square budget of 5bf40062 §2 all give the same powers of $K,\ell,B$. The latter span up to $\ell^\gamma$ with $\gamma<4/5$; choose the codegree slack accordingly.

For clarity the two means compared in reverse KL at a parent of type $a$ are
$$
 \frac{(\ell_{\bar a}-u_{\bar a}) m}{
                    n-N_{\bar a}^{\#}},
          \qquad b(\ell_{\bar a}-u_{\bar a}),
$$
where $m$ is the fresh-row size and $N_{\bar a}^{\#}$ the number of known labels in the child's pool. The counts $\ell_{\bar a}-u_{\bar a}\asymp\ell$ are common, and $N_{\bar a}^{\#}$ has leading term $Dt_a$. This cancels the same-color pair loss $D^2 t_a/n$ in comparing $m$ to $b(n-N_{\bar a}^{\#})$. The compact mean interval in the truncated hypergeometric-to-binomial log ratio is still uniform under (1), even though the two colors have different leading means. The predictable square cap and reverse entropy therefore compare the completed fine trace under the true and integer-lifted laws with $o(1)$ TV.

For surplus positions, the old eligible list is still the current generation's **same-color suffix**, since a child of the parent has the opposite color and cannot attach to an old child in that opposite color. Siblings cannot be adjacent. The delayed raw-mark proof in 5bf40062 §3 is unchanged: discard shallow/short-genealogy candidates; the raw marginal is $c'(x,Y)/D$; mixed private arms are ordinary $P_G$ walks conditional on their anchors, not $p_i A_G$ powers, since the prescribed-count child kernel is uniform among available neighbors. Missing freshness only uses same-color previous parent rows and force-only roots in the relevant pool, and the three-role case is a same-color product upper bound. The recent-window cap $O(B b_0 W/\ell)$ and the cost $\ell^{o(1)}O(B^2 K W^3/\ell^2)=o(1)$ use (5). Thus the exact growing endpoint packet and recorded abstract forest match in TV as before.

Fix $0<\epsilon<1/20$, choose $3/4+\epsilon<\gamma<4/5$, and stop at the first empty queue in $[t_0,2t_0]$, $t_0=\lfloor\ell^{3/4+\epsilon}\rfloor$. On that interval each discovered color count is at least a fixed multiple of $t_0$ by (4). Hence all weighted parent drifts are $-\Omega(t_0/\ell)$ on the good abstract event. Their cumulative negative order $t_0^2/\ell$ dominates both (5) and the martingale range; without any empty time the queue would become negative. The stop therefore succeeds w.h.p. and is a common projection of the exact late prefix. No visible-triangle veto is needed.

## 3. The late hole remains in the audited two-color remainder range

At an empty cut at $\tau$, the determined processed labels are $P_i$, the remaining possible sites $U_i=V\setminus(P_A\cup P_B\cup N(P_{\bar i}))$, and the unseen sizes $s_i=\ell_i-u_i$. The posterior is precisely the pair of independent uniform slices of sizes $s_i$ on these two pools, conditioned disjoint. The conditioning denominator has a constant lower bound because both pool sizes are $n(1-o(1))$ and both selected sizes $O(\sqrt n)$, regardless of their fixed ratio. Both unavailable site sets have size $O(n\tau/\ell)$. The rectangular Gram and degree arguments of 1a26dd2b §1 only use this order, the distinct-label cap, and $|P_i|\le\tau$, so they give
$$
 w_A+w_B=o((\tau/\ell)^2),\quad
 p_U/b=1+o(\tau/\ell),
$$
with the same notation for hole row variances $w_i$ and cross density $p_U$. In particular for $q_i=s_i/|U_i|$ and row means $d_i=p_U|U_{\bar i}|$ we have $q_{\bar i}d_i-bs_{\bar i}=o(\tau/\ell)$. Rectangular Perron compression cancels the two pool cardinalities as before:
$$
 \nu=\sqrt{q_Aq_B}\|A_G|_{U_A\times U_B}\|
       =b\sqrt{s_A s_B}+o(\tau/\ell).
$$
The local first-order deficit may now be computed from the actual population proportions and not the raw two sizes:
$$
 \frac{u_A}{\ell_A}+\frac{u_B}{\ell_B}
 =\tau\frac{\ell_A^{-1}+\beta_A/\ell_B}{1+\beta_A}
            +o(\tau/\ell)=(1+o(1))\,\tau/\ell.
$$
Here (4) supplies the error term, $\beta_A/\ell_B=b$, and $\ell_A\ell_B=\ell^2,\ \ell b=1+O(R^{-1})$. Thus, with $\delta=1-\nu$ and $\mu=b\sqrt{s_A s_B}$,
$$
        \delta=(1+o(1))\,\tau/(2\ell),\qquad
               |\nu-\mu|=o(\delta).                            \tag{6}
$$
In particular the microscopic hole comparisons are in exactly the former $\delta\asymp\ell^{-1/4+\epsilon}$ moving subcritical range.

For completeness, all remainder comparisons of 1a26dd2b retain (6) without an equal-sizes substitution:
- The symmetric weighted cross matrix still has leading eigenvalues $\pm\nu$; its large-entry mixing bound is $C\nu^h/n$ at allowed parity, since both row/Perron scales are bounded above and below. The scale ratio relating it to the mean operator is now bounded by a constant rather than assumed to tend to one; all open excursion, based-cycle, and squared-pair bounds only need this constant. Closed even-walk weights, the two alternating color assignments, and (6) give direct core intensities $\mu^j/j$ for even $j\ge4$.
- The relative Janson factors for no other core and no same-host double-color occupancy use the independent site rates $q_A,q_B$, both $\asymp1/\ell$. The cross overlap sum is still $O(\max_i q_i\,\delta^{-1})=o(1)$, and the exact-size sandwiches for the two unequal cardinalities have the same superpolynomial failures and $o(1)$ relative-intensity costs. This is still relative normalization on the actual disjoint slices.
- In the planted decorations the alternating Poisson offspring means are already $b s_{\bar i}$ at type $i$, so their bounded ratio creates no new entropy term. Squared parent error uses $w_A+w_B=o(\delta^2)$, and the per-color mean error above, as in the balanced argument; site-pool collision repair is restricted to the same $o(\ell)$ explored attachment sizes and the same positive fraction of eligible inserted labels. The susceptibilities and second progeny moments use the bounded Perron weights and the gap in (6), not equality of the two row means.
- In the forest Hellinger comparison the original two class sizes need only be $\Theta(\ell)$: each single-color original blocker sample is uniform, the full disclosed color sets are disjoint, the cross-shaped uniform hole mean-square estimate is unchanged with different class blocking probabilities, and the common-hole forest factor is exactly $(1-p')^{k_Ak_B-e}$. For the mean-square claim of 66a34785 §3 use distinct constants $h_A=\exp(-D\ell_B/n)$, $h_B=\exp(-D\ell_A/n)$ in the two rows. Expanding $a_i(x)=h_i(1+O(g_x))$ on both sides still kills the constant term and pays $O(v+(B+1)/\ell)$ mean; slice variance uses one transposition in the entire original order, with both sizes fixed. The resulting scaled transition and cap errors are the same because the ground-set size is $\Theta(\ell^2)$, and (6) gives the identical rooted-second-moment order.

Thus the entire unseen conditional visible adjacency matches independent $G_{s_A,s_B}(b)$, with exact numbers of leftover positions. At the successful empty queue there are no cross-prefix edges. The exact stopped visible prefix of §2 can now be coupled jointly and extended by this common independent residual law; independently uniformly name positions *within each of the original two color classes*. This proves full labeled TV under (1).

**Projection note.** For any deterministic bipartite submask whose two sides each fit in a balanced host-measurable critical pair of sizes $\ell_*$ (e.g. $\ell_*=\lfloor n/D\rfloor$), extend both ordered classes to $\ell_*$ by unused uniform labels, apply the balanced full critical law, and erase the additional sites and unwanted edges. Its observed edges are therefore again independent at density $b$. The same argument can use an unbalanced critical pair from (1) as a two-sided envelope. This concerns predetermined masks only and does not require revealing any same-color positions.

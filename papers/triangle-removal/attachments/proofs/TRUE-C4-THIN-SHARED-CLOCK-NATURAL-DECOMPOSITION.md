# The natural thin-handoff shared-clock decomposition

Use the **same actual** polynomially thin accepted-step handoff $H$ for every comparison. This note isolates the explicit $8/3$ internal-diagonal restoration and two remaining exterior responses of the shared priority array, and pays all two-extra terms at the natural scale. The prior genuine-prefix calculation removes the independent-occurrence predictor itself. The two exterior signed sums below still need to be evaluated. A leading constant for the actual four-cycle does not follow from the decomposition alone.

Let $p_*=(2n)^{-1/2}$, $N_4=(n)_4/8$, $b_n=N_4p_*^5$, $p=e(H)/\binom n2=n^{-1/2+\epsilon+o(1)}$, $h=np^2$, $q_0=(1+2h)^{-1/2}$. Choose the positive fixed $\epsilon$ sufficiently small after all finite query lists, tail powers and template orders. Unless otherwise noted probabilities given $H$ concern actual triangle-priority continuations. Let $m_e=\widehat m_e(H)$ be the independent-occurrence predictor with all types present as applicable to $H$, and $r_e$ the actual single-edge conditional terminal marginal. Both vanish when $e\notin H$. Write $B_e=m_e-p_*$, $\Delta_e=r_e-m_e$, and $D_e(m)$ for the simple signed three-path derivative of ${\cal T}_{p_*}(m)$ at edge $e$ (between its two endpoints).

For a four-cycle $F$, let $G^{F,-}$ remove the four internal triangle types on its four labels from the continuation's type list, without deleting any graph edge of $H$ (the rest of the array is ordinary and shared). Write $X_e^F$ for the resulting terminal indicator, $r_e^{F,-}$ for its conditional mean, $m_e^{F,-}$ for the analogous private-occurrence mean, and
$$
       C^{F,-}_{ef}=\operatorname{Cov}(X_e^F,X_f^F\mid H).
$$
Define the two exterior signed sums
$$
 \begin{split}
   {\cal J}_{\rm self}(H)&=\sum_{e\in E(H)}D_e(m)\,\Delta_e,\\
   {\cal J}_{\rm adj}(H)&=\sum_{F\simeq C_4}
      \ \sum_{\{e,f\}\subset F:\ e\sim f}
           C^{F,-}_{ef}\prod_{g\in F\setminus\{e,f\}}B_g .
 \end{split}                                                         \tag{1}
$$
Here $e\sim f$ means incident boundary edges. The result is
$$
     \frac{{\cal T}_{q_*^{\rm act}}(A_*)}{b_n}
       =\frac83+\frac{{\cal J}_{\rm self}(H)+{\cal J}_{\rm adj}(H)}{b_n}
                           +o_{\mathbb P}(1),\qquad
       q_*^{\rm act}=M(G_*)/\binom n2.                                 \tag{2}
$$
If ${\cal J}_{\rm self}+{\cal J}_{\rm adj}=o_{\mathbb P}(b_n)$, (2) would prove the natural coefficient $8/3$; the already audited same-size flat candidate requires 2, so exact-size mixing would not rescue it. Neither hypothesis nor separation is claimed here.

## 1. The stopped two-extra budget and the incidence graph distinction

Enroll all four original labels initially, with those rim edges required present for a positive expansion as root seeds. Some seeds serve only as presence constraints; they need not be assayed. Distinct ordinary $H$-births add a new graph label to a pivot edge and two new resources of its color. Record every other adjacency as an extra resource, including seed chords or other initially present but nonrequired rim edges. We use the audited finite-list multiple-defect cut 04384d10 §§1–6 exactly in its stopped annealed form. If there are $k$ required root edges and an explicitly indicated extra count at least two in a complete true query/coupling list, its summed expected weight per four-label template, after expanding signed controls, is at most
$$
        P\,p_*^{\,4-k}p^{k+2}h^C .
$$
Indeed probabilities of surviving assays and true/private differences may be bounded by one; every missing centered control contributes $p_*$. The two-extra budget sums to $n^{1+O(\epsilon)}=o(b_n)$ over all four labels, including separate copies of arrays if several conditional expectations are multiplied. The derivative terms involve only finitely many arrays, so choose $\epsilon$ after the largest $C$. Initial or subsequently suppressed internal types neither require false off-core tests nor violate parent omission; they are a fixed set excluded from all the relevant lists as in de1e97ac §2. There is no deterministic claim of relative error for a pinned incomplete $H$.

For the incidence argument, an ordinary connected component consists of the resources and ordinary triangle factors grown from one seed resource; it is literally a tree. With one extra resource, any nonordinary factor contains that resource; otherwise its latest vertex and its two birth parents give an ordinary factor, or it is an initial internal tag. In the off process these initial internal tags are absent. The one-extra classification of de1e97ac §1 now gives the following sharper distinction:
* If two different original colors meet, they are incident rim seeds, and only **one** nonordinary factor can join their two ordinary trees and the tree of the extra seed. To see uniqueness, if the later endpoint of the extra has two older common neighbors with the earlier endpoint, both are its ordinary parents; the older joining triangle not using the extra is an ordinary birth, so both exceptional factors use just one original color. If there is only one older common neighbor there is just the one exceptional factor. Any newer common neighbor comes from a birth on the extra and is ordinary. The two-color connection is therefore an incidence tree and cannot create a **one-root** repeated type by itself.
* A one-root mismatch between true shared and private-occurrence answers needs a cycle of ordinary resources and added factors in that root's connected incidence region. A tree has a unique non-backtracking path from its single root; two distinct exposed focuses cannot reread a type unless it was their omitted parent. This includes eager candidate reads whose child is not taken. With the one extra, such a cycle can touch only the one original seed color (and possibly the extra seed) by the preceding dichotomy. In particular it cannot produce two separate roots' one-root mismatches or a different color pair's covariance with the same extra.
* In the **natural** unsuppressed process, the extra may instead be an initial chord. Its one or two internal tags touch distinct pairs of boundary resources and the common chord resource. Even including both tags the resulting incidence core is a tree: two triangle factor nodes with exactly one common resource, and distinct boundary leaves. Attaching ordinary descendants preserves that tree. Thus restoring initial tags can change one-root answers using an ordinary tree, but does not create a one-root shared-vs-occurrence mismatch at the same one-extra order.

These statements concern the swept incidence region, not a claim that conditioning on a one-extra geometric event leaves clocks independent. Use actual/private first-read couplings before discrepancy as in 04384d10. For a covariance use coalesced two-root true queries versus independent full genuine arrays (self repeated reads are identical on the two sides as long as no cross-read conflict). For a one-root discrepancy compare a complete one-root genuine array to an independently unfolded occurrence array by synchronizing first reads until a type would be re-assigned. For conditional products, independent copies may be used and enrolled jointly before the corresponding defects are found. One extra capable only of a single self-cycle cannot certify another root's mismatch even in a different array: its geometry does not contain the requisite cycle in the other root region. Likewise a two-root cross-read and a different root's self-cycle require two extras. Use the two-extra budget for these products, **not** an inequality multiplying annealed one-extra event probabilities.

## 2. The private off center is the same on this scale

Closing finitely many candidate types everywhere in the independent cover, without deleting any resources, changes the survival of each presently occupied resource by at most $P q_0/h$ on the good prefix. Here is the direct stability bound. The normalized log product equations of ee0edb8e (1) and 051b91f8 §3 have only $O(1)$ masked candidate summands per resource. In the log equation this is an $O(P/h)$ source and a row-kernel change $O(1/h)$. In remaining incidence equations it changes only the coupled log/message terms; the removed incidence messages can be set to zero and their old values are $O(P/h)$. The same small-ball/variation-of-constants argument with $e^{-sC}$ polylogarithmic in maximum norm bounds the log difference by $P/h$: the incidence difference at remaining sites is $O((P/h)(\|\Delta \ell\|_\infty+\|\Delta I\|_\infty))$, plus the removed $O(P/h)$ sites only as bounded source. The log coefficients beyond $-C$ are $O(P\zeta)$, with the same uniform product lower bound. Absorb the resulting polynomially small feedback, starting at zero messages. Multiplying by the survival $O(q_0)$ proves the stated bound. The perturbation is zero if none of the four internal tags is live at $H$.

Now compare the quartic signed product of $m^{F,-}$ to that of $m$ at each $F$, telescoping one field entry at a time and bounding all remaining signs by $C(q_0 1_{\{g\in H\}}+p_*)$. In each expansion choose $k$ present rim edges, including the perturbed one. For a nonzero perturbation there is an internal tag already present at $H$; its three-edge support together with these rim edges requires at least $k+1$ distinct edges, because there is an initial chord. Taking absolute expectations over the true prefix bounds each term by
$$
              (P/h)\,q_0^{k}p_*^{4-k}p^{k+1}
                   \le Pp_*^5 h^{-1/2},
$$
where $p q_0\asymp p_*$. Thus the entire sum of private off-minus-natural predictor products is $o_{\mathbb P}(b_n)$, without signed inference about $H$. This uses the **private** cover perturbation, not a uniform comparison of actual marginals under restarting a real gate.

## 3. Reduce the actual off field to the two exterior sums

Use the exact conditional decomposition (1) of de1e97ac. A single centered bit vanishes conditionally; three or more centered roots or an opposite-centered pair require two extras to avoid an isolated synchronized read. The two survivors are the product of conditional actual off marginals and the four adjacent covariance terms.

In the product of actual off marginals write
$$
 r_e^{F,-}-p_*=(m_e^{F,-}-p_*)+(r_e^{F,-}-m_e^{F,-}) .
$$
Terms with two or more of the discrepancies require two extras by the incidence distinction in §1, so can be discarded in the summed mean. The linear discrepancy terms can use the **unmodified** private signs and $\Delta_e=r_e-m_e$. To justify the replacement of a sign, the difference is supported on at least one initial internal tag; the accompanying exterior self discrepancy needs an additional noninitial extra. For the difference between the off and unmodified self discrepancies, couple the shared arrays and the cover arrays respectively with the internal tags enabled/disabled. If no such tag is present the differences are identical. If the only extra is the initial diagonal, there is no single-root incidence cycle in either variant. Thus this difference also requires a second extra. All those argument events include the presence of the tested edge and the internal tag in the combined list, so they are covered by the stopped budget of §1. Using §2 for the product of private fields, the genuine off marginal product contributes, up to $o_{\mathbb P}(b_n)$,
$$
                 {\cal T}_{p_*}(m)+\sum_e D_e(m)\Delta_e .
$$
For the adjacent covariance term, replace the other two actual off signs by the two unmodified private signs. A cross-read conflict giving this covariance and a single-root mismatch of either of the other colors cannot occur with the same one extra. Private off-to-natural sign differences need an initial chord, while a two-color covariance in the off process needs a noninitial extra. Thus these replacements also discard only two-extra histories. The adjacent term is exactly ${\cal J}_{\rm adj}(H)$ up to $o_{\mathbb P}(b_n)$.

In particular, to this scale the sole exterior cases are (i) a one-color incidence cycle, affecting the actual one-edge marginal relative to its own cover, and (ii) an adjacent two-color incidence junction using one exceptional factor, affecting the two-root joint law but not creating a one-root cycle. Longer ordinary birth trees may lead to either junction; the statement does not remove their time-dependent branches or set their signed inherited fields to their population means.

## 4. The internal $8/3$ correction concentrates even from the polynomial cut

The same-handoff true internal restoration of [3e4a1d5a §3](TRUE-CENTERED-FOUR-CYCLE-INTERNAL-GATES.md) gives $8/3$ in leading annealed mean. Its conditional sum also concentrates at this cut. For completeness, for each leading positive template with root set $I$ and required boundary set $S$, its exact conditional effect from (1)–(2) of that note is a sign times
$$
  1_{\{I\subset H\}}\int_0^1 j w^{j-1}
     \Pr_{\rm off}(S\hbox{ survives to }1,\ \text{diagonal lives to }w
                       \mid H)\,dw,\qquad j\in\{1,2\}.
$$
Retain its original deterministic center factors. For two disjoint templates use independent future arrays given $H$. The joint positive pin has $(1+o(1))p^{|I_1|+|I_2|}$ uniformly for these finite supports. Given the pins the zero-extra independent occurrence limits are uniformly $Q_0(1)^{|S_1|+|S_2|}Q_0(w_1)Q_0(w_2)$ with relative $o(1)$, $Q_0(w)=(1+2hw)^{-1/2}$; all intended internal tags are suppressed in their queried geometry. The multi-array first-defect bound costs $O(p^{|I_1|+|I_2|+1}h^C)$ annealed, negligible *relative* to this product even at $w_1=w_2=1$ by choosing the fixed cut sufficiently thin. The same uniform estimate applies to each single template. For overlap on $\ell$ labels and $j'$ required edges, bound the conditional effect by its positive support and absorb the finite missing terminal-survival factors by taking the cut thinner. The summed overlap normalized to $b_n^2$ loses $n^{-\ell+j'/2+O(\epsilon)}=o(1)$, since no such four-label support has $2\ell$ edges on any nonempty shared set. Thus each leading conditional sum concentrates at its already computed mean, their signs may be combined, and the expectation of the absolute nonleading total is $o(b_n)$. Consequently the *conditional mean* restoration is $(8/3+o_{\mathbb P}(1))b_n$; there is no globally sampled off graph.

Finally the actual true suffix noise is $o_{\mathbb P}(b_n)$ by the stopped conditional variance proof in ee0edb8e §1, and its ordinary terminal density replacement to $q_*^{\rm act}$ is $o_{\mathbb P}(b_n)$. The independent predictor ${\cal T}_{p_*}(m)=o_{\mathbb P}(b_n)$ by the combined audited polynomial-prefix signed gate calculation #7576759836. Substitution establishes (2).

## 5. The precise remaining window comparison

For any fixed positive suffix-residual priority $t$, the dynamic same-state restoration of the internal tags is already $ (8/3)(1-t^{3/2})$ in these units, by 3e4a1d5a §2. The remaining exterior coefficients in (1) are at the polynomial handoff (priority zero of that continuation) and integrate its **whole** uniform priority interval. A fixed-$t$ relative leading motif law by itself does not pay the concentration or cancellation of a signed inherited control over this entire interval. An approach taking first $n\to\infty$ on $[t,1]$ and then $t\downarrow0$ must provide an actual early-window bound at scale $o_t(1)b_n$, or retain it as a possible contribution. The present decomposition precisely identifies the two exterior signed expressions, the cross-color triangle versus same-color cycle topologies, and the exact already paid internal term. It does not claim numerical values for the two exterior expressions.

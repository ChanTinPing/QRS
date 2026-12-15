# The actual four-cycle correction from restoring its internal triangles

This identifies the exact first-order response to a finite intervention in the **actual** greedy process. For each fixed labelled $C_4$, compare the natural continuation to one with the four triangles on its four labels suppressed, using the *same true initial snapshot*. The response equals $(8/3)(1-t^{3/2})p_*^5$ from any fixed suffix start $t$, and $(8/3)p_*^5$ from a sufficiently thin polynomial handoff. Neither result identifies the unmodified terminal signed cycle itself, since the suppressed baseline could have a signed mean of the same order.

Put $p_*=(2n)^{-1/2}$. For a fixed cycle $F$ write $Z_F(c)=\prod_{e\in F}(A_e-c)$, with a deterministic $c/p_*\to1$, and let $\mathcal B$ be the four possible triangle types on its four vertices. Each triangle type has one diagonal and two boundary edges of $F$. The two types on a diagonal constitute a diamond. The static candidate has a separate **unmodified** signed-count concentration theorem, with limit 2 after normalization by actual density to the fifth power.

## 1. Coupling, protective identities, and rarity bookkeeping

From a common snapshot, run four-label interventions indexed by $K\subseteq\mathcal B$; only the tags in $K$ are enabled in the suffix, and all other priorities are common. A tagged type that is already absent is immaterial. $K=\mathcal B$ gives the usual natural suffix. For $S\subseteq F$, let $\mathcal Q_K(S)$ be the probability that $S$ survives the suffix. Define
$$
         D_J(S)=\sum_{K\subseteq J}(-1)^{|J|-|K|}\mathcal Q_K(S)
                                   \quad(\varnothing\ne J\subseteq\mathcal B).
$$
The natural-minus-off difference is the sum of these Möbius terms, weighted by $(-c)^{4-|S|}$ and summed over $S$. These identities also hold for conditional expectations given the snapshot.

Write $I(S,J)$ for the union of $S$ and the three edges of every tag in $J$. A term $D_J(S)$ in the common-clock coupling vanishes unless all edges of $I(S,J)$ belong to the snapshot: if a tag is absent, its on/off pair agrees exactly; if a requested edge is absent, survival is impossible. Thus the conditional absolute term is at most $2^{|J|}1_{\{I(S,J)\subseteq\mathrm{snapshot}\}}$. At fixed $t\in(0,1)$, a term has negligible signed contribution $o(p_*^5)$ whenever $|I(S,J)|+4-|S|\ge6$, by the true positive snapshot law a83, equation (2). The same bound will be used at the thin snapshot by choosing its exponent small enough.

The only terms with total exponent 5 are:
* A singleton $J=\{T\}$ with $S$ including the two boundary edges $R=E(T)\cap F$. Write $j=|S\setminus R|\in\{0,1,2\}$; $I$ has $3+j$ edges, and $1+1_{\{j=2\}}$ internal triangles.
* A pair $J$ of tags on one diagonal, with $S=F$, so $I$ is the five-edge diamond with two internal triangles.

Indeed a singleton union has $|I|=3+|S\setminus R|$; two tags on different diagonals already use five edges, and adding all of $F$ forces the sixth. Three or four tags use all six. A same-diagonal pair already uses all four boundary edges so requires $S=F$ to avoid an extra centering factor.

Here are the **exact** survival identities in those two leading cases. In the world with all internal tags off let $L\in[0,1]$ be the suffix lifetime of the relevant diagonal, rescaling suffix priorities to $[0,1]$. On $I\subseteq\mathrm{snapshot}$, all target tags are present. If $S\supseteq R$, then
$$
 D_{\{T\}}(S)=-\mathbb E_{\rm off}
          [1_{\{I\subseteq\mathrm{snapshot}\}}1_{\{S\text{ survives}\}}L].
                                                               \tag{1}
$$
For the same-diagonal pair,
$$
 D_J(F)=+\mathbb E_{\rm off}
           [1_{\{I\subseteq\mathrm{snapshot}\}}1_{\{F\text{ survives}\}}L^2].
                                                               \tag{2}
$$
Indeed on the protected survival event all requested resources are live throughout. If any enabled tag were accepted it would delete a requested resource. Conversely, when the tag-free world protects $S$ and the enabled tag priorities are all above the diagonal lifetime, the enabled world is identical along the path, since none of the extra types can be accepted. One may check identity up to the first possible successful tag; no statement about evolution after it is needed. The independent uniform tag clocks are omitted in the off world, so protection gains the factor $(1-L)^k$ for $k$ enabled tags. Its first difference is $-L$, and its second difference is $L^2$. This argument does not assume that a tag edit has small forward effects.

## 2. Actual fixed suffix: coefficient and concentration of the intervention

Use a common actual polynomial handoff followed by uniform priorities, as in a83. $G_t$ denotes the actual graph at priority $t$, $0<t<1$ fixed. For a fixed positive graph $I$ on the four labels, write $e_I=e(I)$, $\tau_I$ for its internal triangles and $p_t=p_*/\sqrt t$. The snapshot law is
$$
                  \Pr(I\subseteq G_t)=(1+o(1))p_t^{e_I}(1-t)^{\tau_I}.
                                                               \tag{3}
$$
Given the censored prefix, priorities of live triangles have independent uniform residual values in $(t,1)$. On the off suffix, the fixed resources of $I$ used in (1) or (2) have independent limiting cavity trees of mean $A=(1-t)/(2t)$, with survival
$$
              Q_t(w)=(1+2Aw)^{-1/2},\qquad Q_t(1)=\sqrt t.          \tag{4}
$$
Here the Palm convergence is conditional on $I\subseteq G_t$ and annealed over the remaining graph and clocks. It follows as in the true single-Palm local law, §5 of 994fc1c4, with the finitely many root resources simultaneously seeded. In detail, a new live factor with a fresh graph vertex costs two edges and one triangle and gives $np_t^2(1-t)=A$. With all four-label types suppressed, the first factor using only already-enrolled graph labels must add at least one new adjacency: on the seeded core graph every contained triangle is suppressed, and at each fresh addition the only new triangle is the birth type. The factor with its parent omitted is not explored twice. Dividing (3) for the enlarged fixed positive certificate by (3) for the seed, any first nonordinary addition loses $n^{-1/2}$ or more, and further attachments cannot undo the loss. The same reasoning for finitely many simultaneous factors gives independent Poisson offspring via factorial moments. Vertex degrees in each fixed-radius neighborhood are tight by the finite path counts. A root survival query to any time $w\le1$ can be truncated by checking decreasing-clock paths of length $\ell$. The limiting expected number of such paths is at most a constant times $(2A)^\ell/\ell!$, so as $n\to\infty$ then $\ell\to\infty$ the truncation error vanishes uniformly in $w$. Marks on the resulting finite lists are independent, and the survival probability on the limit tree solves $Q_t'=-A Q_t^3$, $Q_t(0)=1$, by Poisson thinning of child branches. Thus $L^j=j\int_0^1w^{j-1}1_{\{\text{diagonal live at }w\}}\,dw$ can be used in (1) or (2) by bounded convergence, with the other tested resources surviving independently in the limit. The same argument applies to two vertex-disjoint seed templates and gives independent limits. In particular this use is a bounded survival query, not a claim about unbounded edit stabilization.

For one singleton and a given $S$ in the leading case, the magnitude of (1) is asymptotic to
$$
 p_t^{3+j}(1-t)^{1+1_{\{j=2\}}}
        Q_t(1)^{2+j}\int_0^1 Q_t(w)\,dw .
$$
The normalized sum over the other two boundary edges uses signs $1,-2,1$, and the last term has the extra factor $1-t$ because its positive support contains the second triangle. This sum would be zero in a product snapshot, but equals $-t(1-t)$ after including the common triangle factor. Carrying the negative sign of (1) and powers $c^{2-j}$ gives the positive contribution, per singleton,
$$
 t(1-t)g_1(t)p_*^5(1+o(1)),\qquad
            g_1(t)=\int_0^1[t+(1-t)w]^{-1/2}dw=\frac{2}{1+\sqrt t}.
                                                               \tag{5}
$$
There are four singleton terms. For each same-diagonal pair (2), the snapshot gives $p_t^5(1-t)^2$, survival of the four boundary resources gives $Q_t(1)^4=t^2$, and $\mathbb E L^2=\sqrt t\,g_2(t)$ with
$$
                      g_2(t)=2\int_0^1 w[t+(1-t)w]^{-1/2}dw.
$$
The normalized contribution is therefore $(1-t)^2g_2(t)$ per diagonal. Both diagonal terms and all four singleton terms give
$$
 \frac{\mathbb E[Z_F^{\rm natural}(c)-Z_F^{\rm off\ after\ }t(c)]}{p_*^5}
      \ \longrightarrow\ 2(1-t)^2 g_2(t)+4t(1-t)g_1(t)
      \ =\ \frac83(1-t^{3/2}).                                   \tag{6}
$$
The equality follows by the substitution $z=\sqrt{t+(1-t)w}$ in $g_2$.

There is also a concentration form of (6): sum the suffix conditional-mean difference given $G_t$ over all cycle edge sets (each off world suppresses the types of **that cycle**), and divide by $N_4p_*^5$. The result converges in probability to the right side of (6). For each leading term separately, disjoint-cycle product moments factor at relative precision by (3) and the bounded two-seed neighborhood calculation above; conditional expectation products may use independent suffix clock arrays given $G_t$. For overlapped pairs sharing $s\ge1$ named vertices and $j'$ support edges, relative to $n^8 p_*^{10}$ the summed bound is $O(n^{-s+j'/2})$ from (3), including their explicit centering factors. Every support on four vertices has fewer than $2s$ edges on any $s$ labels, so this vanishes. The nonleading terms have total expected absolute magnitude $o(N_4p_*^5)$ and are discarded by Markov. The limit describes a sum of conditional intervention effects, not a difference between two globally generated terminal adjacency matrices.

## 3. Actual thin handoff: carrying the suppression back to the handoff

Let $H$ be the actual deterministic accepted-step snapshot of edge density $p_0=n^{-1/2+\epsilon+o(1)}$, $h=np_0^2$, with $\epsilon>0$ chosen small as a function of the finitely many roots and templates. Start all continuation clocks at this snapshot. On this $H$ the fixed positive snapshot probability is $(1+o(1))p_0^{e_I}$ even for supports containing triangles; there is **no** $(1-t)^{\tau_I}$ because the uniform continuation times have not run. As in a83 §1, suppressing any fixed collection of internal seed types still has independent-occurrence survival factors $(1+o(1))Q_0(w)$ uniformly on the good $H$, where $Q_0(w)=(1+2hw)^{-1/2}$. We need this for a fixed number of different horizons, one equal to $w$ and the others equal to 1. The same merged one-defect comparison applies: all the internal seed types are suppressed, so sharing in a zero-extra history is impossible. The annealed bad-query budget is $O(p_0^{e_I+1}h^C)$ uniformly over these horizons, since all may be bounded by horizon 1 for the certificate and the existing finite-deletion cavity estimate is time-uniform. The main term is uniformly at least a constant times $p_0^{e_I}Q_0(1)^{|S|+1}$. Choose $\epsilon$ small after $C$ so that $p_0 h^{C+(|S|+1)/2}=o(1)$. Thus the weighted positive survival products are approximated relatively and uniformly in $w$; this includes the no-root-bad-event correction by the stopped positive-template estimate as in a83. In particular time integration in (1)–(2) preserves their relative accuracy. For all nonleading supports, the rough bound of §1 is already $p_*^{\,|I|+4-|S|}n^{\epsilon |I|+o(1)}=o(p_*^5)$, by further decreasing $\epsilon$ if needed.

For a singleton, $p_0 Q_0(1)\sim p_*$ and $p_0\int_0^1 Q_0(w)\,dw=O(p_*)$; there is no extra triangle factor for $j=2$, so its leading normalized alternating sum is $1-2+1=0$. For a same-diagonal pair,
$$
 p_0^5 Q_0(1)^4\,2\int_0^1 w Q_0(w)\,dw
            \ \sim\ \frac43 p_*^5 ,
$$
since $2\int_0^1 w Q_0(w)dw/Q_0(1)\to4/3$. Hence from this actual handoff
$$
   \frac{\mathbb E[Z_F^{\rm natural}(c)-Z_F^{\rm off\ after\ }H(c)]}
          {p_*^5}\ \longrightarrow\ \frac83 .                      \tag{7}
$$
This is an annealed, true-process comparison on a shared $H$. The small exponent is chosen first and then fixed as $n\to\infty$; no joint thinning/time limit is used in (7).

## 4. What remains for a same-size separation

Equations (6)–(7) remove uncertainty about the contribution of *restoring all four internal tags after the common snapshot*. Other possible order-$p_*^5$ terms are entirely in the off baseline, not in that intervention difference. In particular:

1. The full survival cumulant of the off continuation must still be controlled jointly with the signed query field inherited from the actual $H$. Even an inherited $O(p_0^5)$ signed four-cycle would not be negligible: four independent thinnings multiply by $Q_0(1)^4$, leaving a term larger than $p_*^5$ by $p_0/p_*$. Terms mixing inherited and new centered factors also need bounds.
2. The connected one-extra geometry pins a four-root factor support to the internal two-triangle chord core (see the deterministic lemma in a57c2794 §5). This is promising for an off-continuation fully centered cumulant, but does not identify or eliminate the inherited terms. Suppression **from $K_n$** would remove the core before the handoff as well, but the resulting snapshot is different. Comparison of its signed history with the actual $H$ used in (7) is a separate task and is not supplied by the fixed suffix proof.
3. A natural statistic needs a joint second moment (or suitable concentration) for the off baseline, and an actual-density centering argument, rather than applying a fixed-$t$ intervention mean to the unmodified graph. Candidate concentration at the graph's own $q_M$ is already available separately. No claim about the true limiting $T_{q_M}$, a deterministic prescribed exact-size fiber, or exclusion of the three-conditioned candidate is made here.

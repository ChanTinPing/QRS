# Zigzag X. A sparse tag formula and the menu above half phase

We use the fresh graph, notation and repair interface of [IX](HIGH-MENU.md). This is an alternative to the upper-interior comparison in [HHKK §4](https://hexagonmath.org/pdf/2611.00582v1#page=9). Only §1 here is also needed in the two-count range. In particular no background probability for avoiding all largest sets enters these positive second moments.

## 1. Tag formula for $\delta>1/3$

Let $R$ consist of the internal pairs of one or two cap-$b$ partitions of possibly different residues of size $x=n-O(a\mu)$ (the same profile when there are two). Write $Q=\binom b2$, $M=\mu_b(n)=n^{1+\delta+o(1)}$ as in IX. Use deterministic present-edge fields $|t_e|\le n^{-1+o(1)}$, of either sign. On the $b$-sets $U$ take deterministic tag exponents $0\le\gamma_U\le n^{-\delta+o(1)}$, probabilities $z_U=1-e^{-\gamma_U}$ and
$$
                    J=\sum_U q^Q z_U,\qquad
                    J_e=\sum_{U\supset e} q^Q z_U .
$$
Write $I_U$ for the indicator of independence in the product graph and $X_e$ for its present-edge bit. If $\mathcal F$ is the collection of fully forced $b$-sets, then
$$
 \begin{split}
 \log\mathbb E\left[\mathbf1_{R\ {\rm absent}}
       \exp\{\sum_e t_e(X_e-p)-\sum_U \gamma_U I_U\}\right]
 \le{}&|R|\log q-J-\sum_{U\in\mathcal F}\gamma_U\\
 &-p\sum_{e\in R}(t_e+J_e/q)
                +\tfrac{pq}2\sum_e(t_e+J_e/q)^2+o(1).             \tag{1}
 \end{split}
$$
This holds with equality to the indicated precision for a single partition, and also for two partitions **if the left-hand side omits the tags of sets with at least two forced pairs that are not fully forced**, leaving the right-hand side unchanged. The latter is a pointwise upper envelope of the original nonnegative integrand. Fully forced sets are precisely the distinct top classes as in VII. No estimate of the number of independent omitted sets is used in (1).

Here are all changes to the hazard proof in [VII §2](SPARSE-AND-REPAIR.md). The intensity $M\max z_U$ is now at most $n^{1+o(1)}$, so the two-forced-pair baseline error and Taylor remainder are at most $n^{-1+o(1)}$. For the retained generic events (at most one forced pair), the summed adjacent joint probabilities are at most $n^{o(1)}$; their size-two covariance calculation again changes by $o(1)$ upon discarding candidates touching a forced pair in that calculation. Intersections from three to $b-1$ cost at most
$n^{-1+o(1)}+n^{-\delta+o(1)}$
by the two endpoints with these new parameters. The two-seed extension proof of VII §2 gives at most $n^{-1+o(1)}+n^{-\delta+o(1)}$ additional conditional mean for a third retained candidate, including the $\sum b^{2l}q^{l^2}=n^{o(1)}$ bound when the seeds are almost equal. The signed odds tilt changes each bounded collection of candidate probabilities by a relative $n^{-1+o(1)}$ or less. Thus all errors in VII (5) tend to zero. In the single case the non-fully-forced omitted active mean is bounded by
$$
       n^{1+o(1)}\left(n^{-2}+\frac n{\mu_{b-1}(x)}\right)=o(1),
$$
using V (9)'s group sum, since $\mu_{b-1}(x)=n^{2+\delta+o(1)}$. For two partitions with the indicated omissions no restoration step is needed. This proves (1). In particular there is no Taylor truncation of $J$ itself in this lemma.

## 2. Positive comparison for fixed limiting phase $\delta>1/2$

For the remainder of this note suppose $1/2<\delta<1$. Fix $\epsilon>0$. At $K=\lceil K_{\mathcal A}+\epsilon w_a\rceil$ select a size $s$ maximizing $N_s e^{H_K(s)}$ over the entire actual menu in IX. Take the rounded cap-$b$ profile on $x=n-as$, $K-s$ classes. Write $P,f,E=Pq^f$ as in VI, $k=k_b$, $N=\binom x2$, $m_x=\mu_b(x)$, and
$$
    \beta=k/m_x,\quad S=k^2/m_x,\quad B=pf^2/(qN),\qquad T_0=f/(qN).
$$
Then
$$
           \log(N_sE)-S/2\ge c_\epsilon\sqrt\mu\, L                 \tag{2}
$$
for large $n$ on the good menu event: the $K$-slope of IX gives an increase $(1+o(1))\epsilon(1-\phi)\sqrt\mu\, L$ over the root, grouping by size costs $O(L)$, and VI rounding and IX (3) cost $O(L^3)+o(\sqrt{S_0})=o(\sqrt\mu\,L)$. No deficit bound for nearly maximal matchings is needed.

On the fresh graph use VII's product weight with the top size now $b$:
$$
 W_V=\exp\left\{\frac{f-kQ}{qN}(M_V-pN)-\beta(X_b(V)-m_x)\right\},
$$
where $M_V$ is the number of present edges in $V$. Equations (2) and (3) of VII hold with the present parameters and $T_0$ in place of $T$. In fact (1) above supplies the avoidance estimate. The effective fields equal the corresponding sums of $T_0$ up to $O(\beta L/n)$, and $m_x\beta^3=n^{1-2\delta+o(1)}=o(1)$ gives the same count terms. In particular the untruncated single mean summed over placements is $(1+o(1))E e^{-(B+S)/2}$.

Choose constants $(1-\delta)/2<\eta<\delta/2$ and $1-\delta<\zeta<1/2$. Impose VI §2's two one-sided restrictions as before, and truncate each term at $\log W_V\le n^\eta$. The loss is $o(1)$ relatively by the single-power calculation at $u=1+1/\sqrt S$: the log moment ratio is $(B+S)/(2S)+o(1)$, whereas the cutoff pays $n^\eta/\sqrt S\to\infty$. Middle and near pairs cost $o(1)$ in the normalized second moment by VI §5 as in VII (8), with cutoff $n^\eta$, single price $(B+S)/2$, and (2).

For clarity we check the **two different residues** in the sparse part, whose identical classes cover less than $x/L^3$ vertices. Use a cutoff $n^\zeta$ on all nontrivial cell points. The large-occupancy proof of VII §3 applies with $b$ the top size and largest summed activity $n^{1-\delta+o(1)}$ at that size; size $b-1$ costs $n^{-\delta+o(1)}$. Thus the tail $\exp(-n^{\zeta-o(1)})$ suffices even with the crude extra factors $\exp(O(S+L^2))$. In the small part use the same notation $C=V\cap V'$, $f_{i,C},k_{i,C},g,j$ as in VII (3). Uniformly
$$
 \begin{split}
 k_{i,C}&=k+O(a\mu),\\
 -\beta(k_{1,C}+k_{2,C})+\beta^2\mu_b(|C|)&=-S+O(L^C)
 \end{split}                                                       \tag{3}
$$
where in an error term $L^C$ denotes a fixed power of $L$. Indeed $|V\setminus C|\le 2a\mu$, $\beta=O(1/\mu)$ and $\mu_b(|C|)/m_x=1+O(a^2\mu/n)$. Also $\beta j=o(1)$ in the small part.

Take $1/2<\sigma<\delta$. Under uniform placement, the local counts differ from $k\mu_b(|C|)/m_x$, $f\binom{|C|}2/N$ by at most $n^\sigma$ except on probability $\exp(-n^{2\sigma-1-o(1)})$, by transpositions. To bound their exceptional **weighted** contribution, condition on the offending placement and use the same small-cell sum as VII §3 for the other one. Its size-$b$ activity is at most $S+o(1)$, since $\beta S=o(1)$, and size two costs $O(L^2)$. Thus (3) cancels the $S$ even on exceptional placements; only a fixed log power remains in the exponent. This avoids requiring $\sigma$ so large that it is incompatible with $\beta n^\sigma=o(1)$.

On typical placements substitute the two expectations. The joint falling denominator is asymptotically its power as $2\zeta<1$. The size-two activity $f_{1,C} f/N$ and top activity $\beta k_{1,C}$ cancel the two remaining corrections in VII (3), and the other sizes contribute $o(1)$. Hence the sparse normalized moment is at most $1+o(1)$. Together with the first mean this gives IX (10) with the full event $B$ there and $C_0=N_s E e^{-(B+S)/2}$. The composition restrictions can be dropped in the uncut first law, whose free-edge tilt is increasing. The repair conclusion therefore gives, with high probability, $\chi\le K+o(w_a)$.

Finally $w_b=o(w_a)$ for $\delta>1/2$. The lower bound IX (7), with fixed large $z$ and then tightness in IX (9), gives $\chi\ge K_\mathcal A-o_{\mathbb P}(w_a)$. Since $\epsilon$ was arbitrary, IX (4) now gives
$$
            \chi=K_n-w_a(T-\mu)/\sqrt\mu+o_{\mathbb P}(w_a).        \tag{4}
$$
Here $T=|\mathcal A|$. This proves the one-count normal window directly for every such limiting phase. Nothing here assumes $w_b=o(w_a)$ when the limiting phase **equals** $1/2$.

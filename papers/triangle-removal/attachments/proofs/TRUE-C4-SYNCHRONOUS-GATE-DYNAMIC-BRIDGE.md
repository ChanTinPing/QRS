# Carrying the four-cycle predictor along the actual deletion history

This note joins the genuine thick and thin handoff interfaces without a direct thick-to-terminal clock coupling. It follows the deterministic independent-occurrence predictor on each genuinely reached graph and isolates one signed predictable drift. In particular it proves the $n^{5/3}$ bound for that predictor through every fixed cut exponent $\epsilon>2/21$; the genuinely thin terminal prediction cut is not yet reached by the absolute drift bound.

Let $H_i$ be the genuine accepted-step graph, $p_i=M(H_i)/\binom n2$, $h_i=np_i^2$, $d_i=np_i$, and $p_*=(2n)^{-1/2}$. Use $m_i=\widehat m(H_i)$ for the independent-occurrence cavity field (zero for absent edges), not the true conditional marginal. For a symmetric off-diagonal array $m$, write
$$
 F(m)={\cal T}_{p_*}(m),\qquad D_e(m)=\partial_{m_e}F(m),
$$
so $D_{\{u,v\}}$ has one term for each injective signed 3-path from $u$ to $v$. The matrix diagonal is zero. The sign center stays at the same terminal nominal $p_*$ during every actual step; changing $p_i$ only renormalizes the estimates of the matrix of weights.

Choose $p_H=n^{-1/2+\epsilon_H+o(1)}$ with $2/15<\epsilon_H<1/6$, and $p_L=n^{-1/2+\epsilon_L+o(1)}$ with any fixed $0<\epsilon_L<\epsilon_H$. The cuts are deterministic accepted counts rounded to the process lattice. On the real stopped trajectory use codegrees and degrees as in 0c5c27b0 (2), and the wheel/link semigroup input of fbc14c0e §3. Choose the fixed wheel list using the lower exponent and track it uniformly by the genuine prefix stopping theorem, not by a union of snapshot statements. Logarithm powers may depend on this fixed list and the endpoint exponents.

## 1. Separate one-step transport from the predictable vector

At a good pre-state $H$, let $T$ denote a possible selected real triangle and let $q^T(a)$ be the survival array on independent covers with type $T$ independently made a time-zero deletion at each occurrence with probability $a$. Then $q^T(0)=m(H)$ and $q^T(1)=m(H-E(T))$ exactly. The single-occurrence generator sum is zero. The corrected synchronous-gate proof 051b91f8 §§2–4, (4), (11), (12) with its mixed-norm correction supplies the following **distinct** quantities. With $q_0=(1+2h)^{-1/2}$, $P=\operatorname{polylog}(n)$, and $\mathfrak T$ the real number of live triangles, they are
$$
 \begin{split}
   &0\le q_e^T(a)\le Cq_0 A_{H,e},\qquad
      \|m(H-E(T))-m(H)\|_1\le Pq_0
         &&\text{for every single actual deletion};\\
   &\rho_e(H):=\mathbb E_i[m_{i+1,e}-m_{i,e}]
     =\frac{1}{\mathfrak T}\int_0^1(1-a)\sum_{T\subset H}(q_e^T)''(a)\,da,
       \qquad |\rho_e(H)|\le Pq_0/\mathfrak T
         &&\text{for each occupied resource}.                         \tag{1}
 \end{split}
$$
The first line is from the first-derivative aggregate **over resources for a fixed type**, not from the second line's signed type aggregate **at a fixed resource**. These deterministic gate estimates require only the good current graph/operator bounds and a fixed positive lower density exponent for absorption. The cover identity and the corrected max/mixed norm estimates apply starting at the denser $p_H$, since their source bounds use only the same inputs including $c_e=O(h)$. No separately guarded next graph is needed for the first line: its gate interpolation includes the potentially stopped last jump. The true Markov transition selects $T$ uniformly on live triangles.

## 2. Quadratic error and genuine martingale are below the target

For any $m$ on the straight segment between the two endpoints of this step, (1) implies
$$
 |m-p_*(J-I)|\le C h^{-1/2} S,\qquad S=A_H+p(J-I).
$$
The nonnegative matrix $S$ has row sums $O(d)$, distinct-endpoint entries of $S^2$ of order $O(h)$, and diagonal entries of $S^2$ of order $O(d)$. Thus $\max_e |D_e(m)|=O(h^{-3/2}d(1+h))=O(\sqrt n)$, with the intermediate row corresponding to the endpoint paid by the diagonal of $S^2$. The simple-cycle Hessian has zero diagonal by squarefreeness. For adjacent distinct edges it is bounded by a two-path between their other endpoints, at most $C h^{-1}(S^2)_{uv}=O(1)$ for $u\ne v$. For disjoint edges there are at most two completing pairs, each bounded by $O(h^{-1})$. Thus every Hessian coordinate along the segment is $O(1)$.

Let $m'=m(H-E(T))$. Taylor and (1) give
$$
 F(m')-F(m)=\sum_{e\in E(H)} D_e(m)(m'_e-m_e)+O(P/h), \qquad
 \mathbb E_i\Delta F(m_i)=\sum_{e\in E(H_i)}D_e(m_i)\rho_e(H_i)
                                     +O(P/h_i).                      \tag{2}
$$
The center is common with no time or density derivative. The accumulated remainder is $O(Pn/p_L)$, since there are $\binom n2/3$ steps per unit density and $\sum_i h_i^{-1}=O(n/p_L)$. The conditional squared-step bound is $O(Pn/h_i)$ by (1) and the gradient sup bound. Stop on the first failing pre-state, counting the jump out of the last good pre-state. The stopped martingale variance is $O(Pn^2/p_L)$, and its size is $O_{\mathbb P}(Pn/\sqrt{p_L})$, also uniformly over intermediate cuts by the maximal inequality. Both errors are $o_{\mathbb P}(n^{3/2})$ for every fixed positive lower exponent. Removing the stop costs only the high-probability joint guard. The remaining term is the **predictable signed pairing**
$$
      {\cal I}_{H,L}
         =\sum_{i=i_H}^{i_L-1}\sum_{e\in E(H_i)}D_e(m_i)\rho_e(H_i).
                                                                         \tag{3}
$$
Equations (1) and (3) use only genuinely visited pre-states and deterministic functions thereof. They avoid a Palm division at a graph close to actual termination.

## 3. Weighted restricted Gram and the $2/21$ range

At a good pre-state write $m-p_*(J-I)=r_0(B+E)$, with $r_0=p_*/p$, $B=A_H-p(J-I)$, $E=m/r_0-A_H$. The uniform ungated field estimate fbc14c0e §3 has $|E|\le \alpha A_H$ with $\alpha\le P h^{-1/2}$. Put $W=B+E$. Then
$$
 |(W^2)_{uv}|\le P\sqrt h\ (u\ne v),\qquad
 (W^2)_{uu}\le Cd,\qquad
 \|W^2\|_{\rm F}^2\le P nd^2.                                          \tag{4}
$$
Indeed $|BE|\le\alpha S A_H$ entrywise, and $S A_H$ has off-diagonal entries $O(h)$ and diagonal $O(d)$. Use its transpose for $EB$, and $|E^2|\le\alpha^2A_H^2$. Add the original $B^2$ estimates. This avoids an unrestricted operator-norm perturbation of $B$.

Each restricted Gram $\|P_vW^2P_v\|_{\rm op}\le P d\sqrt h$, with $P_v$ the projection to the original occupied neighbor set, so $\sum_v\sum_{u\in N_H(v)}|(W^3)_{uv}|^2\le Pnd^3\sqrt h$. The repeated-endpoint correction to $(W^3)_{uv}$ is $W_{uv}[(W^2)_{uu}+(W^2)_{vv}-W_{uv}^2]$, order $O(d)$ per occupied pair. Cauchy–Schwarz over occupied pairs and multiplication by $r_0^3$ give
$$
             \sum_{e\in E(H)}|D_e(m)|
                 \le P r_0^3nd^2h^{1/4}\le P n^2h^{-1/4}.            \tag{5}
$$
Since $\mathfrak T\asymp ndh=n^{3/2}h^{3/2}$, the uncorrected but valid pointwise bound (1) times (5) gives one step of (3) at most $P\sqrt n\,h^{-9/4}$. With $p=\sqrt{h/n}$, $dp=dh/(2\sqrt{nh})$, summing on the deterministic grid gives
$$
                        |{\cal I}_{H,L}|\le P n^2 h_L^{-7/4};         \tag{6}
$$
the last lattice endpoint is dominated by the displayed integral bound. This is $o(n^{5/3})$ when $\epsilon_L>2/21$. The starting predictor is $o_{\mathbb P}(n^{5/3})$ by the genuine weighted thick estimate. Consequently this bound propagates to the genuine prefix's computable predictor for every fixed $\epsilon_L>2/21$ below the upper cut. Larger polynomial exponents are covered by the thick estimate. No genuine suffix comparison at $\epsilon_L>2/21$ is asserted.

## 4. Exact signed criterion at the genuinely thin endpoint

If $L$ is chosen as in ee0edb8e with fixed $\eta<1/6$, that note compares the ordinary true terminal statistic at its actual $q_*=M(G_*)/\binom n2$ to $F(m_L)$ at $o_{\mathbb P}(n^{5/3})$. Actual terminal randomness and actual-density replacement enter only at this point. Thus from the genuine thick starting bound and (2)–(3),
$$
                 {\cal T}_{q_*}(A_*)={\cal I}_{H,L}
                                         +o_{\mathbb P}(n^{5/3}).      \tag{7}
$$
The predictable pairing may now start at any intermediate real cut covered by §3. It is supported entirely on those polynomial-prefix states. In contrast to a thick-to-terminal comparison, the right side has no unknown thick-cut future-noise hypothesis. The missing estimate is precisely a signed cancellation between the predictor gradient and the signed same-type gate drift at lower densities.

If a uniform stronger envelope $Pq_0/(\sqrt h\,\mathfrak T)$ is supplied throughout an overlap interval starting above $2/21$, the same calculation replaces (6) by $P n^2h_L^{-9/4}$, a sufficient range $\epsilon_L>2/27$. The audited leading gate cancellation states its inputs from a reference cut below $1/12$; this note does not silently continue it through the gap above $1/12$. The rigorous unconditional range here is $2/21$, not $2/27$ or the genuinely thin cutoff. Equation (7) does not determine the natural four-cycle coefficient or prove actual wedge repair.

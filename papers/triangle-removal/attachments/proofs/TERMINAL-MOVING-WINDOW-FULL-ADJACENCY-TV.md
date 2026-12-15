# JSP-000960 — Full adjacency TV in a polynomially moving subcritical window

**New theorem, awaiting independent review.** Let $G$ be the actual terminal graph of random greedy triangle deletion on $n$ vertices, $D$ its actual mean degree, and $H_r$ the labelled block induced by a uniform ordered sample of $r\asymp\sqrt n$ vertices. Set $p_G=D/(n-1)$ and $\delta=1-rD/n$. For every fixed $\varepsilon>0$, if $\delta\to0$ and $\delta\ge r^{-1/7+\varepsilon}$ with probability tending to one, then
$$
 d_{\rm TV}\bigl(\mathcal L(H_r\mid G),\
           \mathcal L(G(r,p_G)\mid\text{no triangles})\bigr)
                                      =o_{\mathbb P}(1).       \tag{1}
$$
This is about the **entire labelled adjacency matrix**, not only its size census, ring marginal, or random tree-shape probes. The TV distance to ordinary unconditioned $G(r,p_G)$ tends to $1-e^{-1/6}$ in this moving window. The density is calibrated to actual $D$; this theorem does not reach the true critical scale $r^{-1/3}$ or replace $p_G$ by a density determined solely by $n$.

The earlier moving-window results gave tree shapes retaining their census and the full decorated cyclic marginal. The missing comparison concerned the entire forest, including its sizes, **given the non-tree graph**. We do not try to make the observed tree census independent of cyclic mass; their vertex masses must sum to $r$. Instead compare conditional forests by a reversible chain that can merge, split, or rearrange trees. The sample's hole graph conserves its local edge density to square-mean accuracy $o(1/r)$ after relative normalization; one must cancel the common random fluctuation in its degree and its size. Combined with homomorphism estimates for small forests, this is sufficient for the chain's Hellinger energy.

## 1. Inputs and reduction to a conditional forest

Work with the good deterministic-host inputs of 56c1a59d §1. In particular $D,r\asymp\sqrt n$, relative maximum degree discrepancy $\eta\le n^{-c}$, normalized non-Perron spectrum $\le n^{-c}$ for some fixed $c>0$, distinct-pair codegree bound $B+1\le r^\zeta$, and relative degree variance $v\le r^{-1+\zeta}$ with $\zeta>0$ arbitrarily small fixed. We choose slack in exponents and then take $n\to\infty$. Denote host relative degrees by $g_x=d_x/D-1$. The uniform block has, with superpolynomially high probability, maximum vertex degree at most $\tfrac12\log^2 n$ by the hypergeometric tail. Taking $K=\lceil A\delta^{-2}\log r\rceil$ for a suitably large fixed $A$, the moving size proof gives probability $O(r^{-20})$, say, of any component larger than $K$: increase $A$ in its uniform exponential rooted progeny bound and sum over the $r$ positions. Its Perron coupling also gives
$$
        \mathbb E\sum_{i=1}^r |C(i)|^4 = O(r\delta^{-7}).       \tag{2}
$$
To obtain the fourth moment, continue its recurrence for a sum of independent branching children: after removing the individual fourth-moment term $M m_4$, with $M=p_+A_G$, the inhomogeneous term is bounded by a constant times
$$
       (1+\|M m_1\|_\infty)^4
       +(1+\|M m_1\|_\infty)^2\|M m_2\|_\infty
       +\|M m_2\|_\infty^2
       +(1+\|M m_1\|_\infty)\|M m_3\|_\infty .
$$
This is $O(\delta^{-6})$ from the first three moments. The Perron-weighted resolvent costs $O(\delta^{-1})$. Truncate depth first and then use monotone convergence. The failure of the independent upper sample comparison has superpolynomial probability, negligible at the maximum possible value $r^4$. This proves (2) for the true fixed-size block.

Let $\sigma$ record the complete induced labelled graph of all **non-tree components**, with their subset of sample positions. All other positions, a set of size $t$, form a forest. The reference conditional law $Q_\sigma$ of $G(r,p_G)\mid$ no triangles, given identical $\sigma$, is exactly the weighted graphic-forest law on those $t$ positions:
$$
           Q_\sigma(F)\propto \theta^{|E(F)|},
                    \qquad \theta=p_G/(1-p_G).                \tag{3}
$$
All cross edges to $\sigma$ are absent and contribute a constant, and no tree can contain a triangle. For any $\sigma$ of positive true probability the prescribed outside graph is triangle-free, so this reference conditional is well-defined. The true conditional law is $P_\sigma$. By the rooted cyclic bound of 7e433a7e (2), the expected vertex mass on non-tree components is $O(B\delta^{-2})=o(r)$. Thus $t\ge r/2$ with probability $1-o(1)$. We discard $t<r/2$ at the TV level as an event of the observed data, not as a multiplied conditional-energy cost.

It suffices to show $\mathbb E_\sigma[d_{\rm TV}(P_\sigma,Q_\sigma)^2\mathbf 1_{t\ge r/2}]=o(1)$. To replace the marginal of $\sigma$ afterwards, apply the full decorated cyclic **marginal** comparison of 7e433a7e, applicable in the wider window $\delta\ge r^{-1/4+\varepsilon'}$. Both true and reference have no complex component with probability tending to one. Label exchangeability means that the unlabelled component bag, on that event, has the same uniform sample-position labelling kernel under both laws. Nothing here assumes a comparison of the joint tree census and cyclic bag.

## 2. Hole-graph density conservation

Let $S$ be the actual uniform $r$-subset of the $n$-vertex host and $U=V\setminus\bigcup_{z\in S}N[z]$ its hole set. Write $N_U=|U|$, $D_U$ for the mean degree of $G[U]$, $p_0=D/n$, and
$$
          C=A_G-p_0{\bf1}{\bf1}^{\mathsf T},\qquad
                      J_U={\bf1}_U^{\mathsf T}C{\bf1}_U .
$$
On $N_U\ge c_0 n$, the relative density discrepancy is exactly
$$
            (D_U/N_U)/p_0-1=nJ_U/(D N_U^2).                   \tag{4}
$$
We show
$$
                  \mathbb E\left[\left(J_U/(nD)\right)^2\right]
                                 =o(1/r).                     \tag{5}
$$
In this estimate do not bound the random degree and random size deviations separately.

For mean control set $a_x=e^{-r d_x/n}$ and $I_x={\bf1}_{\{x\in U\}}$. For $x\ne y$, closed neighborhoods intersect in at most $B+2$, so the exact hypergeometric no-hit probability expanded in the denominator gives
$$
           \mathbb E I_x I_y=a_x a_y(1+O((B+1)/r)).
$$
The same calculation for one label gives $\mathbb E I_x=a_x(1+O(1/r))$. The diagonal term in $J_U$ is negligible at scale $nD$, since $C_{xx}=-D/n$. Also $\sum_{xy}|C_{xy}|\le2nD$. Write $a=e^{-rD/n}({\bf1}+h)$; then $|h_x|\le C_0|g_x|$. The constant term in $a^{\mathsf T}C a$ is zero, the linear term is $O(nDv)$ because $C{\bf1}=Dg$, and the quadratic term is $O(nDv)$ because $\|C\|=O(D)$. It follows that
$$
                   |\mathbb E J_U|/(nD)
                                  \le O(v+(B+1)/r).           \tag{6}
$$

For variance use the simultaneous degree concentration of 56c1a59d §2, in the baseline $x\notin S$: it applies to $d_U(x)=|N(x)\cap U|$ even when $x\notin U$. The cardinality estimate around $a_0n$, $a_0=e^{-rD/n}$, follows as well: $\mathbb E N_U=a_0 n+O(n[v+1/r])$ from the one-label formula and $\sum g=0$; a one-label swap changes $N_U$ by at most $2(\Delta+1)$. The permutation bounded-difference inequality therefore gives deviation $O(n\log^3 n/\sqrt r)$ with superpolynomially high probability. Combining these, uniformly over $x\notin S$,
$$
 |(C{\bf1}_U)_x|\le D\epsilon_n,\qquad \epsilon_n=o(1),         \tag{7}
$$
also with superpolynomially high probability, with deterministic $\epsilon_n$ on our good-host class. For example a constant multiple of $\eta+\log^3 n\sqrt{(B+1)/r}+v+1/r$ suffices. The crude bound $O(D)$ holds always.

Replace one uniform selected label of $S$ with an independent uniform label outside $S$, giving $S'$ and hole set $U'$. Both samples are uniform. By symmetry $C=C^{\mathsf T}$,
$$
              J_{U'}-J_U
                =({\bf1}_{U'}-{\bf1}_U)^{\mathsf T}
                                      C({\bf1}_{U'}+{\bf1}_U).
$$
The indicator difference has $O(D)$ nonzero entries. At most two of these are in $S\cup S'$, since labels still selected on both sides cannot change their hole status. On the simultaneous good events for $S,S'$, (7) gives $|J_{U'}-J_U|\le C_0(D^2\epsilon_n+D)$. Off those events the difference is at most $C_0D^2$ by the crude bound; the probability is superpolynomially small. The slice variance inequality gives
$$
 \operatorname{Var}(J_U)\le C_0 r\,\mathbb E(J_{U'}-J_U)^2
                \le C_0 r(D^4\epsilon_n^2+D^2)+o(1).
$$
One can see the first inequality by exposing the ordered uniform $r$-sample: couple two possible next labels by transposing them in all remaining draws and apply Jensen to the squared difference between conditional means. The final sets are identical or differ by one swap. After averaging the histories, the nonidentical pairs have the uniform adjacent-pair law by label symmetry of the sampling construction (the function $J$ is evaluated only afterwards). Sum the conditional variances over the $r$ exposure steps. Since $r,D\asymp\sqrt n$, division by $(nD)^2$ gives $O(\epsilon_n^2/r+r^{-3})$. Equation (6), $v\le r^{-1+\zeta}$, and $B+1\le r^\zeta$ now prove (5).

If one omits $k\le3K$ sample labels before making holes, the hole set is enlarged by $O(kD)$ vertices. The crude bound $|C{\bf1}_W|_\infty=O(D)$ holds for every $W$, so the same difference identity changes $J$ by at most $O(kD^2)$, or relative $O(k/r)$ after division by $nD$. Also $N_U\ge c_0 n$ on the common good event and enlargement preserves it. Thus every such adapted omitted slot set has relative density error at most
$$
                 C_0\bigl(|J_U|/(nD)+K/r\bigr)                 \tag{8}
$$
using the same single true-sample baseline $U$. Importantly $K=o(\sqrt r)$ in this window. No assertion of independent concentrations for many omitted sets is used.

## 3. Reference forest chain with the right total update weight

Fix $\sigma$ with $t\ge r/2$, let $M=\binom t2$ be the ground set size of its graphic matroid, and introduce **$M$ dummy elements**. Use the independent-set generating polynomial of degree $M$,
$$
       \sum_{F\ {\rm forest}} y^{M-|E(F)|}\theta^{|E(F)|}
                                                     z_{E(F)} .
$$
It is completely log-concave by the matroid independent-set theorem of Brändén–Huh and Anari–Liu–Oveis Gharan–Vinzant ([statement and polarization, Theorem 16 and Proposition 18 here](https://arxiv.org/pdf/2004.07220#page=10)); the factor $\theta$ just scales the real variables. Polarize $y$ among the $M$ distinct dummies. Thus conditional on $F$ the lift chooses $M-a$ dummies uniformly, where $a=|E(F)|$, and a lifted state has weight proportional to $\theta^a/\binom M{M-a}$. The [log-concave down-up spectral gap theorem](https://annals.math.princeton.edu/2024/199-1/p04) gives gap at least $1/M$ for the resulting chain on $M$-sets (also stated on [p. 3 of the forest sampling paper](https://arxiv.org/pdf/2004.07220#page=3)). This is the **original** independent-set polynomial, not its complement, and uses the ground-set degree $M$, not the graphic matroid rank $t-1$.

In each step delete a uniformly chosen element of the current $M$-set, then extend it back to an $M$-set with probabilities proportional to the lift weights. Let $\mathcal P(F,F')$ be its projected forest transition. It is reversible for $Q_\sigma$; its transition law is invariant under dummy permutations, or one may directly apply the lifted gap to functions of $F$ only. Three types of nontrivial projections occur, with these **scaled** bounds:
$$
 \begin{array}{c|c}
 \text{specified move} & M\mathcal P(F,F')\text{ upper bound}\\\hline
 \text{delete real edge }f & 1\\
 \text{add real edge }e & \theta\\
 \text{delete specified }f,\text{ add specified }e&\theta/(M-a+1).
 \end{array}                                                  \tag{9}
$$
To verify them, put $d=M-a$. Down a dummy: there are $a+1$ ways to put back a dummy, and the ratio of one feasible real addition's weight to the sum of these dummy weights is
$$
            \theta\binom M d/[(a+1)\binom M{d-1}]=\theta/d.
$$
The down probability $d/M$ gives the second bound. Down a specified real $f$: its probability is $1/M$, and every dummy up corresponds to the same deletion of $f$, proving the first bound. There are $a$ available dummy options in this case, and the ratio of a real up's weight to their total is $\theta\binom M{d+1}/[a\binom M d]=\theta/(d+1)$, proving the third. A forbidden real addition has probability zero; every dummy up used in the bounds is possible because removing a real edge preserves acyclicity. Since $a\le t-1$, $t\ge r/2$, and $\theta=O(1/r)$, these bounds are uniform, including almost maximal forests. Thus total transition weight after multiplying by $M$ is $O(r)$, and total true-edge swaps weigh $O(1)$; replacing $M$ by the rank in the polarization is neither needed nor justified here.

## 4. Local forest ratios on a shared exterior

Consider a pair $F,F'$ related by (9). Let $J$ be the union of the components touching an endpoint of a changed edge, in $F\cup F'$. Equivalently it is the union of the touched components in either graph separately. For an exchange at most three components of $F$ are in $J$ (one for the deleted edge, at most two for the added edge). There are no edges to the outside of $J$ in either state, and the outer graph is identical. For any fixed ordered host assignment $\varphi$ of the positions outside $J$, including the specified $\sigma$, let $U_\varphi$ be what remains after deleting these labels and their closed neighborhoods. The two joint true weights $P_\sigma(F,\varphi),P_\sigma(F',\varphi)$ are proportional to the numbers of injective induced embeddings of $F[J]$ and $F'[J]$ into the **same** $G[U_\varphi]$, with identical proportionality constant: the underlying injection was uniform. An infeasible outside assignment contributes zero in both states.

On a good sample, all actual component sizes are at most $K$ and degrees at most $\frac12\log^2 n$. Then $j=|J|\le3K$, and both $F[J]$, $F'[J]$ have maximum degree at most $b=\lceil\log^2 n\rceil$. For any labelled forest $L$ on these $j$ positions with $e_L$ edges, the hole concentration and branching message estimates, 56c1a59d §§2–4 give
$$
 \operatorname{ind}(L,G[U_\varphi])
      =N_\varphi^{\,j-e_L}D_\varphi^{\,e_L}
                       \left(1+O(j^2 r^{-1+O(\zeta)})\right).  \tag{10}
$$
Indeed unrestricted hom counts multiply over trees, contributing log error $O(j b^2 v_\varphi)$. Under their product uniform-homomorphism law, expose each tree parent-first. Each next nonroot label has probability at most $C_0/D_\varphi$ per neighbor by the normalized message formula; each new root has probability at most $C_0/N_\varphi$ per label by its stationary-root weighting and uniformly near-one normalized fields. For imposing all chords and intersections, if the later label is a new root cost $O((D_\varphi+1)/N_\varphi)=O(1/r)$ for a given earlier label and its neighbor set. If it is a child, collision costs $O(1/r)$ and unwanted adjacency costs $O(B/r)$ by codegree, on the no-collision event where its parent differs from the earlier label unless the adjacency was required. Union over pairs pays $O(j^2(B+1)/r)$. The all-omissions version of 56c1a59d §2 gives $v_\varphi\le C_0(v+(B+1)\log^6 n/r+(j(B+1)/r)^2)$. These bounds prove (10) with no dependence on the number of possible forest shapes. Since $j\le3K$, the total relative error is $o(1)$.

By (3), $Q_\sigma(F')/Q_\sigma(F)=\theta^{e_{F'}-e_F}$ (where $e_F=|E(F)|$). Define $L(F,\varphi)=P_\sigma(F,\varphi)/Q_\sigma(F)$. Then (10) and (8) give, whenever the good sample bounds hold,
$$
 \left|\log\!\frac{L(F',\varphi)}{L(F,\varphi)}\right|
 \le C_0 \left[j^2 r^{-1+O(\zeta)}
       +{\bf1}_{\{e_F\ne e_{F'}\}}
                              \bigl(|J_U|/(nD)+K/r+1/r\bigr)\right]. \tag{11}
$$
The $O(1/r)$ term uses $\theta/(D/n)=1+O(1/r)$. The local density discrepancy cancels completely for a same-edge-count exchange. The baseline $U$ in (11) may be that of the sampled source $F$; its uniform comparison to $U_\varphi$ holds under the full true sample. If the right side of (8) is not small enough to pass from relative to logarithmic error, its contribution is still bounded by a constant times the squared right side in the clipped Hellinger estimate below. For example work on $|J_U|/(nD)\le c_1$ for a sufficiently small constant and charge the rest by Markov from (5). We never require that the true exterior assignment measure conditioned on $F$ equal that conditioned on $F'$.

## 5. Hellinger energy closes all levels of the forest

Put $L(F)=P_\sigma(F)/Q_\sigma(F)$. Squared TV is at most $\operatorname{Var}_{Q_\sigma}\sqrt L$, and the lifted gap bounds this variance by $M$ times the projected chain's Dirichlet form of $\sqrt L$. In each term, with the appropriate shared exterior assignments from §4, the reverse triangle inequality for two Euclidean norms gives the **upper** bound
$$
 (\sqrt{L(F)}-\sqrt{L(F')})^2
       \le \sum_\varphi
                    (\sqrt{L(F,\varphi)}-\sqrt{L(F',\varphi)})^2 .
$$
For two nonnegative values $a,b$, this latter summand is at most
$C_0(a+b)\min(1,\log^2(a/b))$, with the natural one-zero and two-zero conventions. Multiply by $Q_\sigma(F)\mathcal P(F,F')$; reversibility makes the contribution from $b$ equal to that from $a$ after exchanging the two graphs. The shared slot set $J$ was symmetric in the pair, so both choices sum over the same definition of exterior. The resulting upper bound on the squared TV is a constant times the following true-source expectation: sample $F,\varphi$ according to the actual conditional law (equivalently use the actual host assignment and retain only the needed positions for each move), then sum the clipped error from (11) squared over moves with weights $M\mathcal P(F,F')$. This is legitimate even though different moves reveal different exterior subsets: the marginals of the same underlying true full injection are used separately in each term.

Now average over all $\sigma$ with $t\ge r/2$ and over the original sample before conditioning. The total scaled move weight is $O(r)$. The events of failure of the common hole concentration, of the degree cap, or of the size cap may be charged by the clipped bound 1 times this $O(r)$, hence contribute $o(1)$. The contribution from the density term of (11) is, by (5),(8),
$$
               O\!\left(r\,\mathbb E(J_U/(nD))^2+K^2/r+1/r\right)
                                     =o(1).                    \tag{12}
$$

For the shape/count term let $s_i=|C(i)|$ in the sampled source graph. Use $(\sum_{l=1}^4 s_{i_l})^4\le C_0\sum_{l=1}^4 s_{i_l}^4$ for the endpoints of the altered edges, an upper bound on $j^4$. On forest edges, $\sum_{uv\in E(F)}(s_u^4+s_v^4)\le2\sum_i s_i^4$, because a tree of size $s$ has at most $s$ edges. On potential insertions, the same sum over all unordered pairs is at most $r\sum_i s_i^4$. Apply (9) to these deterministic sums: deletions have weight $\le1$; insertions $\le C_0/r$; swaps $\le C_0/r^3$, with at most $r$ choices of the deleted real edge and $O(r^2)$ choices of the insert. Thus
$$
          \sum_{F'} M\mathcal P(F,F')j(F,F')^4
                                     \le C_0\sum_i s_i^4 .
$$
This bound does not require typical degrees for the reference chain. By (2) its expectation is $O(r\delta^{-7})$. Multiplying by the squared coefficient $r^{-2+O(\zeta)}$ in (11) gives $O(r^{-1+O(\zeta)}\delta^{-7})=o(1)$ in the claimed window, choosing $\zeta$ sufficiently small. Together with (12) and the discarded $\sigma$ cases this proves the conditional forest comparison. Jensen converts the average squared TV bound to the average TV.

Finally glue the non-tree marginal as in §1. This proves (1) for the full labelled graph, with the reference conditional forest automatically matching total vertex mass of the observed cyclic data. Under the independent-edge reference, the triangle count converges to Poisson$(1/6)$ by fixed factorial moments since $rp_G\to1$, or use the cyclic marginal proof §5. Its TV distance to its own conditioning is exactly the triangle occurrence probability. The triangle inequality and (1) give the ordinary-ER distance claimed above.

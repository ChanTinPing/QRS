# Zigzag VII. The two sparse moments and the transfer back to the graph

We give the remaining positive-threshold calculations on the lower side of the zigzag. These are based on [HHKK §3](https://hexagonmath.org/pdf/2611.00582v1#page=6); the weighted product comparison is their construction. Below we include the hazard remainders, the mixed slot calculation with [V](TRANSITION-AVOIDANCE.md)'s extension normalization, and the two different laws used in the repair. All references to [VI](LEFTOVER-PROFILES.md) are to the lower profile range.

## 1. Setup and assertion

Set $p=q=1/2$, $L=\log n$, $A=2/\log2$. Write $\alpha_0(n)-b=1+\delta+o(1)$, $c=b-1$, $m=\mu_b(n)=n^{1+\delta+o(1)}$.

* For $0\le\delta<1/3$ use only size $b$. At $\delta=0$ this convention covers both phase endpoints. Let $\max(\delta,.15)<v<1/2$ be fixed, except that for $\delta=0$ any $0<v<1/2$ is allowed.
* For $\delta=1/3$ use both $b$ and $a=b+1$, with no restriction on the direction of convergence of the phase. Put $v=1/4$.

In the actual graph expose all independent $b$-sets $Y$, so the larger family is also determined. As in VI §5 remove close hulls from the size-$b$ **selection menu only**, retaining size-$a$ labels in the mixed case. Consider a nonempty list of $N_0$ distinct matchings of one type $(s,t)$ in this menu, each with residual size $x=n-bs-at\ge(.95-o(1))n$, $at=o(n)$, and the common rounded profile of VI §1 on this size. Thus $E=Pq^f$ as in VI (1), and $N=\binom x2$. Assume
$$
                           \log(N_0 E)\ge c_0 n^v                    \tag{1}
$$
for a fixed $c_0>0$. For $\delta=0$ require $bs=o(n)$. For the transition require $|\lambda_V-\kappa f|\le n^{1/6+o(1)}$ for all residues, with notation of V. We use the geometry of V and separation (12) of VI; their simultaneous events have probability $1-o(1)$. The discrepancy bound is verified separately in VIII.

**Assertion.** Conditional on such $Y$, with probability $1-o(1)$ one of these matchings admits a cap coloring of its residue with at most the profile's number of classes plus $o(n^v)$ extra colors. At $\delta=1/3$ no extra colors are required. Estimates are uniform for choices depending on $Y$ alone.

## 2. Product moments before repair

For $\delta<1/3$ first take a fresh, independent product graph on all $n$ vertices. In this section there are no holes. On a residue $V$ let $M_V$ be its edge count and $X_c(V)$ its independent $c$-set count. Write
$$
 Q=\binom c2,\quad m_x=\mu_c(x),\quad k=k_c,\quad
 \beta=k/m_x,\quad S=k^2/m_x,\quad B=pf^2/(qN),\quad
 T=f/(qN),\quad \theta=(f-kQ)/(qN).
$$
The HHKK weight is increasing in present edges:
$$
                  W_V=\exp\{\theta(M_V-pN)-\beta(X_c(V)-m_x)\}.
$$
Put $d=-A\log(x/n)\le .15+o(1)$. Then $m_x=n^{2+\delta-d+o(1)}$, $\beta\le n^{-.85+o(1)}$, $S\le n^{.15+o(1)}$ (at the endpoints $S=n^{o(1)}$), and $B=O(L^2)$. Write $A_\pi$ for properness. For $1/2\le u\le2$ the single expectation is
$$
           \mathbb E[\mathbf1_{A_\pi}W_V^u]
                       =q^f\exp\{(B+S)(u^2/2-u)+o(1)\}.           \tag{2}
$$
For two partitions on $V,V'$ of this profile, put $C=V\cap V'$, $N_C=\binom{|C|}2$, and use $g,f_{1,C},f_{2,C}$ of V (4). Write $k_{1,C},k_{2,C}$ for the respective numbers of top classes contained in $C$, and $j$ for the number of identical top classes. Relative to the product of the two single means at $u=1$, the pair expectation is at most
$$
 \begin{split}
 2^g\exp\{&
 -pT(f_{1,C}+f_{2,C}-2g)+pq T^2N_C\\
 &+\beta^2\mu_c(|C|)-\beta(k_{1,C}+k_{2,C}-2j)+o(1)\}.
 \end{split}                                                       \tag{3}
$$

Here are details giving relative $1+o(1)$ precision. Attach independent private tags to $c$-sets $U$, of probabilities $z_U=1-e^{-\gamma_U}$, where $\gamma_U=u\beta\mathbf1_{U\subset V}$ or $\beta(\mathbf1_{U\subset V}+\mathbf1_{U\subset V'})$. Avoidance of tagged independent sets gives the negative count factor. Denote the union of forced pairs by $R$ and the sum of edge fields by $\theta_e$. Set $J=\sum_U z_U q^Q$, $J_e=\sum_{U\supset e}z_U q^Q$. Under forcing $R$ absent and tilting other **present** odds by $e^{\theta_e}$, the log of this avoidance probability is at most
$$
 -J+p\sum_e\theta_e J_e-\frac pq\sum_{e\in R}J_e
          +\frac p{2q}\sum_e J_e^2
          -\sum_{U\ {\rm fully\ forced}}\gamma_U+o(1).             \tag{4}
$$
For one partition this is an equality. A fully forced $c$-set is necessarily a top class: if it uses two different first rows they must be in a common second column, and every remaining point must also be in it. Here points off a residue are regarded as singleton parts. These private tag costs are exact.

For completeness we detail the approximation for the other candidates. Retain those containing at most one forced pair. The remaining ones can be ignored for the upper bound. In the single case the omitted, non-fully-forced total active mean is $o(1)$: use the group sum in V (9) with $c$ points in place of $b$ and no full $c$-group. Two forced pairs cost $n^{-2+o(1)}$ or $n^{1+o(1)}/\mu_{c-1}(x)\le n^{-1.85+o(1)}$ at the large endpoint. Multiply by at most $\mu_c(n)\max z_U\le n^{1.15+o(1)}$. Harris restores these omitted terms with relative error $o(1)$.

We recall the elementary second-order avoidance rule. For product monomial events $A_i$ (all specified bits must be one, using absence bits and private tags), make events adjacent if their supports meet. Write $p_i=\Pr(A_i)$ and $\Delta_r$ for the sum of joint probabilities over connected unordered $r$-tuples of distinct events. If $\max p_i,\max_i\sum_{j\sim i}p_j\le 1/2$, the log avoidance probability is
$$
 -\sum p_i+\sum_{\{i,j\}:i\sim j}[\Pr(A_iA_j)-p_i p_j]
       +O\big(\sum p_i^2+(\max p_i)\Delta_2+\Delta_3\big).          \tag{5}
$$
Indeed in the ordered hazard of $i$ first condition on avoiding nonneighbor predecessors. The remaining factor multiplying $p_i$ is the ratio of avoidance of neighbor predecessors with and without forcing $A_i$. For each of these probabilities use first-order inclusion-exclusion, with errors bounded by the sum of pair intersections under that conditioning. Harris gives the unconditional pair upper bounds in each respective product law, and the conditional hazard bound of V §3 controls the change in each single term by the sum over adjacent nonneighbor predecessors. The denominator is at least one half. Expanding the ratio, products of terms with distinct indices are bounded after multiplication by $p_i$ by connected triple probabilities (positive association), and repetitions by $O((\max p_i)\Delta_2)$ in total. Summing logs adds $O(\sum p_i^2)$ since the hazards are at most $p_i$.

Write $z_*=\max z_U$, $M=\mu_c(n)z_*\le n^{1.15+o(1)}$. The retained candidates have individual probabilities at most $2z_*q^Q$, and the neighbor mean is at most $M n^{-2+o(1)}$. Summing the first-order means gives $J-p\sum\theta_eJ_e+(p/q)\sum_{e\in R}J_e+o(1)$: the odds expansion has relative quadratic cost $O(L^6/n^2)$, two forced pairs in the baseline count cost $n^{-2+o(1)}$ by $\Delta_R=O(L)$, and the mixed error of forcing and tilting is of the same order. These estimates are absolute after multiplying by $M$.

For two candidates meeting in two points the covariance is the baseline product times $p/q$, apart from tilt changes and pairs using a forced edge. By symmetry of the ambient count a prescribed bounded number of candidate sets with this intersection meets the graph $R$ in at least one edge on a fraction at most $n^{-1+o(1)}$ of choices. This suffices even without spatial uniformity of $z_U$, by using $z_*$ and the total ambient bound $M^2 n^{-2+o(1)}\le n^{.30+o(1)}$. For intersections $3,\ldots,c-1$ the joint contribution is $o(1)$: the two endpoint bounds as in III are $M^2 n^{-3+o(1)}$ and $M z_* n^{-1+o(1)}$, and at most two forced edges need restoring. This also controls the excess terms in $\sum J_e^2$, including the negligible diagonal by direct counting. Hence the covariance sum is $p\sum J_e^2/(2q)+o(1)$.

For the triple bound, condition on any adjacent pair of retained candidates. The conditional expected number of further adjacent candidates is at most $n^{-.85+o(1)}$. To see it, for intersection $2\le i\le .8c$ with their union, use
$2z_*\binom{2c}i\binom n{c-i}q^{Q-\binom i2}$.
The sum is at most $M n^{-2+o(1)}$ by the small-end and growing-$i$ bounds. For larger intersection write $r=c-i$ and orient the two seeds so the new candidate uses fewer exclusive vertices on the second side, say $l$ of them. There are at most $c^{r+2l}n^r$ choices per orientation (choose $l$ from the second exclusive side and omit $r+l$ from the first seed). At least $r(2c-r-1)/2+l^2$ unforced-by-seeds pairs are required, allowing one further forced edge. Thus the conditional sum here is bounded by
$$
 4z_*\sum_{r<.2c}(cn)^r q^{r(2c-r-1)/2}
                \sum_{l\ge0}c^{2l}q^{l^2}
                              \le z_* n^{o(1)}.
$$
The last sum is $\exp(O((\log c)^2))$, even when the seeds are almost identical. This proves $\Delta_3=o(1)$ since $\Delta_2\le n^{.30+o(1)}$. Formula (5) now proves (4).

The remaining edge normalizers combine with (4) into
$$
             -p\sum_{e\in R}(\theta_e+J_e/q)
                 +\frac{pq}2\sum_e(\theta_e+J_e/q)^2.
$$
Here the free/forced distinction in the quadratic term costs $o(1)$ as $|R|=O(nL)$. The effective field is $uT$ on one residue or $T(\mathbf1_{e\subset V}+\mathbf1_{e\subset V'})$ up to $O(\beta L/n)$, using $1-e^{-s}=s+O(s^2)$. Finally $-J$ plus the deterministic count centering contributes $u^2 S/2$ in the single case, or $S+\beta^2\mu_c(|C|)$ for two copies, to $o(1)$ by $\beta^3m_x=o(1)$. Fully forced tags cost $uS$ or $2S+\beta(k_{1,C}+k_{2,C}-2j)$ respectively. This gives (2) and (3).

## 3. Sparse placement averages in the two laws

At $\delta=1/3$ work directly in the conditional graph, not the fresh product graph. Use $W_V$ and $B,\lambda_V,\xi$ of V, with field $T=f/(qN)$, keeping only admissible placements. The placement-averaged single term is $q^f e^{-B/2-\xi}(1+o(1))$ by V (3). For the product law the single average is $q^f e^{-(B+S)/2}(1+o(1))$ by (2).

For either law impose the increasing one-sided restrictions in VI §2 on each term, so that any surviving pair satisfies VI (3). In taking a single expectation the restrictions refer to *all* possible competing classes in the whole graph, not to a random second partition. Under the untruncated single weight conditioned on being proper, the law on free edges dominates the fair one (in the transition this includes the increasing avoidance event). Thus VI §2 loses $o(1)$ of the single mean, uniformly in each retained placement. In upper bounds on the pair sum we may drop the restrictions **after** keeping their deterministic consequence (3) of VI.

For any fixed two residues, average over independent uniform placements of the profile. We show that pairs whose identical classes cover less than $x/L^3$ vertices contribute at most $1+o(1)$ times the squared single average, uniformly. Let $u$ be their total number of points in nontrivial cells, identical classes included.

**Large occupancy.** For $u>n^{9/20}$ it suffices to bound the sum of $2^g$: all other factors in (3) or the nonsparse version of V (4), after normalization, are at most $\exp(O(n^{2/5}+n^{1/3+o(1)}+L^2))$ (in the product use $S\le n^{.15+o(1)}$). Expose all actual nontrivial cells. Fix the first partition and use the second uniform permutation. A size-$i$ cell has summed activity at most
$$
                   A_i=k_{\rm all}^2\binom ci(c)_i
                                  2^{\binom i2} x^{-i},             \tag{6}
$$
where $k_{\rm all}$ is the total number of classes. The joint denominator correction is $x^u/(x)_u$. For cells of size $>.8c$ their total points $u_1$ are at most $x/L^3+O(L^4)$ by VI (3). Thus the correction is at most $\exp(O(u_1/L^3)+2(u-u_1))$ by taking their denominator first and using $(x-u_1)_z\ge((x-u_1)/e)^z$ for the rest. Charge an additional $e^{i/c}$ per cell. The sum of modified activities is at most $n^{.15+o(1)}$: size two contributes $O(L^2)$, the range $3\le i\le.8c$ is $o(1)$ using $A_i\le n^{2-i+o(1)}$ for bounded $i$ and $\log A_i\le(2-(.2-o(1))i)L$ for growing $i$, and the high end uses
$$
 \frac{A_{i+1}}{A_i}=\frac{2^i(c-i)^2}{(i+1)x},\qquad
       A_c\le n^{d-\delta+o(1)},\qquad A_{c-1}\le n^{d-\delta-1+o(1)}.
$$
Here $d=-A\log(x/n)$ applies also in the transition. The exponential series now gives a tail $\exp(-n^{9/20-o(1)})$, sufficient in both laws.

**Typical local counts.** The local pair counts $f_{i,C}$ and local top counts $k_{i,C}$ whenever used can be replaced by
$$
                f N_C/N,\qquad k\mu_c(|C|)/m_x                     \tag{7}
$$
in the exponential factors and activities, provided their errors are at most $n^{.8}$. The costs are $o(1)$ since $T=O(L/n)$ and $\beta\le n^{-.85+o(1)}$. Failures have uniform placement probability $\exp(-n^{.6-o(1)})$ by permutation exposure (a transposition changes at most $O(L)$ pairs and two classes). Their weighted contribution is negligible: condition on the offending partition, use (6) for the other one and the same crude extra factors as above. In the small occupancy range the full denominator correction is $1+o(1)$. Also $Tg=o(1)$.

**Product law, small occupancy.** Keep the $e^{2\beta j}$ term from (3) together with $2^g$. For size two write the factor as $1+1$ and optionally record that cell. For all sizes at least three record the cell and charge its entire multiplier. The summed size-two activity, now using actual available row pairs in $C$ and column slots, is $f_{1,C}f/N+o(1)$. Sizes $3,\ldots,c-1$ total $o(1)$ by (6). At size $c$ the activity is
$e^{2\beta} k_{1,C}k/m_x+o(1)=\beta k_{1,C}+o(1)$
since $\beta S=o(1)$. In these counts one may drop the requirement that a recorded cell is the entire intersection once its points and slots have been assigned. The sum over collections is bounded by the exponential series, unordered within each size. Substitution of (7) shows the size-two activity cancels the remaining edge factor of (3), while the size-$c$ activity cancels the remaining count factor. This proves the required bound.

**Conditional law, small occupancy.** Here use V (4). Keep the factor $2^{h'}$ for the second partition when placing the ordinary cells. The ordinary size-two activity is the same as before, and *all* larger activities total $o(1)$ since $d-\delta<-.18$. We justify that the additional cost of the holes is at most $e^{\lambda_{V'}+o(1)}$ in the exponential-series upper bound.

Indeed assign the indicated cells of total size at most $n^{9/20}$. The expansion of internal holes involving at least one unassigned point costs at most
$$
            (1+o(1))\exp\{\lambda_{V'}+O(n^{9/20}\Delta_H c/x)\}
                         =e^{\lambda_{V'}+o(1)}
$$
as in V §5. The joint denominator treats all assigned points plus at most $2n^{2/5}$ further points at relative cost $1+o(1)$. Within a recorded cell there is at most one possible hole, by admissibility of the first partition. Allowing a factor two on all larger cells is harmless; at size two the extra activity is at most $O(n^{2/5} f/N)=o(1)$ since there are at most $n^{2/5}$ row holes.

Finally a marked hole between two different recorded cells requires the same column class. Such links form a matching of the recorded cells by admissibility of the second partition. In the upper sum the column assignments for different groups of $i$ points can be chosen independently with weights $(|U|)_i$ for column $U$, dropping slot disjointness. Every column probability is at most $1/k_c$ since $k_c\asymp n/L$ top columns attain the largest weight. Thus each specified link costs at most $1/k_c$, even allowing $c^2$ choices for its endpoints. The sum over link matchings costs at most $\exp(O(n^{9/10} c^2/k_c))=1+o(1)$. This proves the asserted hole bound. The $e^{-\lambda_{V'}}$ in V (4) cancels it; the first partition's $2^h e^{-\lambda_V}$ averages to $1+o(1)$ by V. The ordinary activity cancels the edge factor just as above, and the extension exponent $-2\xi$ cancels against the squared single mean. This completes the sparse comparison.

## 4. Truncation and the two-moment conclusion

Use a cutoff $\log W_V\le H_0$ with $H_0=n^{v/2}$ at an endpoint, $H_0=n^{(v+.15)/2}$ in the fixed interior, and $H_0=n^{.21}$ at the transition. Then $H_0=o(n^v)$. Formula (2) at $u=2$, or the squared-power version of V (3) using $|\lambda_V-\kappa f|\le n^{1/6+o(1)}$, shows the lost fraction of the weighted single mean is $o(1)$. In either case the retained single sum over the $P$ partitions on each residue is $(1+o(1))E e^{-J_0}$, with $J_0=(B+S)/2$ in the product case and $J_0=B/2+\xi$ in the transition, hence $J_0=o(n^v)$.

For the near and middle terms fix a first matching and a first partition. Drop its cutoff and its one-sided restrictions in the probability bound, retaining admissibility where needed and the deterministic pair property VI (3). Keep the second weight only via its upper bound $e^{H_0}$. Under the untruncated weighted first law VI §5 gives, after division by the full second sum $N_0 E e^{-J_0}$, the bound
$$
 e^{H_0+J_0}\left(
           e^{-\Omega(n/L^3)}+\frac{\exp(O(L^5))}{N_0 E}
           \right)=o(1).                                           \tag{8}
$$
Thus the full retained count has relative second moment $1+o(1)$ by §3. In the transition this immediately proves the assertion, since the graph already has the exact conditional law and all matched classes are truly independent.

## 5. Repair without assuming a conditional product graph

In the remaining cases the concentration just proved concerns a fresh product graph, **not** the graph with the labels $Y$. Bias the fresh graph by its retained count and choose a term proportionally. The graph marginal is $o(1)$ away in total variation from the unbiased product graph by Cauchy–Schwarz. Moreover the joint law of graph and chosen term is $o(1)$ away from its untruncated counterpart without one-sided restrictions, since the total lost first mean is $o(1)$ relatively. In that counterpart the matching index is uniform, and given it the partition placement is uniform, by permutation symmetry. Given the chosen term the remaining free present edges dominate the product ones by Harris. Both facts will be used, but not by claiming the graph marginal and chosen term are independent.

Represent the fresh graph by iid uniforms $U_e$, with edges present at $U_e<p$ (sample independent conditional uniforms within their proper halves after the bias). Force $H$ absent and use the same $U_e$ on remaining pairs in a fixed order to generate the graph conditional on $Y$. Under unbiased uniforms, given the already generated past, the next edge must be present with conditional probability
$$
                      \frac{p}{1-q\eta_e},
$$
where $\eta_e$ is the probability of an additional label through $e$ if $e$ were absent, given the past and avoidance of further labels not using $e$, in the product completion law. This is the same elementary hazard as in V. Take the edge present below this new threshold. The output under unbiased uniforms is exactly the desired graph. Under the chosen biased marginal its output law is within $o(1)$ of that law, by total variation contraction. Outside $H$, every initially present edge stays present.

To bound damage use instead the untruncated joint term law just described. For $e$ internal to the chosen residual partition and not in $H$, its uniform on the absent half is independent of the past since the weight uses only edge bits. The probability it is added is at most a constant times $\eta_e$. Bound this hazard by the union bound over candidate $b$-sets through $e$, dropping the increasing avoidance in the product completion by Harris. Required absences in the generated past imply corresponding fresh absences outside $H$. Given the chosen partition, any such specified past absences off its internal pairs cost at most their product probability by domination. Together with the still-unrevealed absences in the hazard bound this gives, up to an absolute factor, the following upper bound on the mean number of damaged pairs, for each matching:
$$
 \sum_{|U|=b}2^{-\binom b2+|H[U]|}
              \mathbb E_\pi[R_\pi(U)2^{R_\pi(U)}],                 \tag{9}
$$
where $R_\pi(U)$ counts the internal residual pairs among the points of $U$ and $\pi$ is uniform. Counting already known labels in this upper bound causes no problem.

The sum of the first factors is $O(n^{1+\delta+o(1)})$ by the geometry and support expansion of V §2, also for smaller $\delta$: near-base activity at $M=b$ is $n^{o(1)}$ since $|Y|\le m n^{o(1)}$ and $m(b)_b2^{\binom b2}/(n)_b=1$. For the second factor V (9)'s placement calculation gives uniformly
$$
 \mathbb E_\pi[R_\pi(U)2^{R_\pi(U)}]
             \le n^{-1+o(1)}+n^{1+o(1)}/m_x,
$$
allowing $O(b^2)$ for the prefactor. Thus (9) is at most $n^{\max(\delta,d)+o(1)}=o(n^v)$ with a power saving, including $d=o(1)$ at endpoints. Markov and the two total-variation comparisons bound the number of damaged pairs by $o(n^v)$ with probability tending to one in the actual conditional model. Give one endpoint of each damaged pair a fresh color, and append the matched independent classes. This proves the assertion.

# Warning I. A sharp regular-colourability reduction, including the equality case

This part reduces the problem to the information inequality (4), proved in [Warning II](WARNING-LOW.md). The motivation is the [ACG upper criterion](https://arxiv.org/abs/1812.09691) and the warning-cover approach to colouring, e.g. [Coja-Oghlan](https://arxiv.org/abs/1305.0177). The local-limit input is [Marked Pairings](MARKED-PAIRINGS.md).

Fix $k$ large, $m=k-1$, $L=\log m$, $d=(2k-1)\log k-1+O(L/m)$ an integer. The graph has $n$ labelled vertices of degree $d$, $N=dn$ even, and we first use a uniform pairing of its distinct sockets. The limit in $n$ is always taken first. All entropy logarithms are natural.

## 1. Messages, first moment and an arithmetic exclusion

The alphabet is $\mathcal C=[k]\cup\{*\}$. Put $\vartheta_*=\alpha$, $\vartheta_i=p=(1-\alpha)/k$ for colours $i$. For $t$ iid inputs of law $\vartheta$, write $M_t$ for the number of missing **colours**, $Z_t=\Pr(M_t\ge1)$. Choose $\alpha$ solving
$$
 \alpha=\Pr(M_{d-1}\ge2)/Z_{d-1},\qquad
 \alpha=(1+O(L/m))/(2m). \tag{1}
$$
Indeed throughout $[.4/m,.6/m]$ the first three binomial moments of $M_{d-1}$ are $(1+O(L/m))/m$, $(1+O(L/m))/(2m^2)$, $O(m^{-3})$ respectively, by $\binom ki(1-ip)^{d-1}$. Thus continuity gives such a solution. Any such choice suffices below. Set
$$
 q=1-kp^2,\qquad \Sigma=\log Z_d-\tfrac d2\log q. \tag{2}
$$

A valid star is an ordered word $(y_1,\ldots,y_d)$ of incoming messages missing at least one colour. Its centre $C$ is the unique missing colour when there is exactly one (hard) and $*$ otherwise (soft). The outgoing message $x_j$ is the centre computed from the other $d-1$ inputs. The planted star law $\pi$ is iid $\vartheta$ conditioned on validity. Opposite ports of an edge must have reversed states $(x,y)$ and $(y,x)$. By (1), before conditioning the last input, the output from the other $d-1$ inputs has law $\vartheta$ given their validity. Therefore
$$
 Z_d=qZ_{d-1},\qquad
 \varpi_{xy}=\Pr_\pi[(x_j,y_j)=(x,y)]=\frac{\vartheta_x\vartheta_y}{q}B_{xy},\quad
 B_{xy}=\mathbf1_{\{x=y=*\ {\rm or}\ x\ne y\}}. \tag{3}
$$
We call a consistent configuration of stars a warning assignment. This is not by itself a colouring.

**There is no zero case in (2).** Necessarily $\Sigma\ne0$ at any solution (1) for integers $k\ge3,d\ge3$. To see this put $u=1/p$ and
$$
 R_j(u)=\sum_{i=1}^k(-1)^{i+1}\binom ki(u-i)^j,
 \qquad Z_j=u^{-j}R_j(u).
$$
By (3), $(u^2-k)R_{d-1}(u)-uR_d(u)=0$. Its leading term is $-ku^{d-1}$ because $R_j-u^j$ has degree at most $j-k$ and coefficients divisible by $k!$, by finite differences of monomials. If $\Sigma=0$, also $R_d(u)^2-(u^2-k)^d=0$. For any prime $\ell\mid k-1$, the first polynomial reduces to $-ku^{d-1}$ modulo $\ell$, preserving its degree, while the second has nonzero constant term $-(-k)^d$ there. Hence they cannot have a common algebraic root: e.g. the root of the first is integral over $\mathbb Z_{(\ell)}$ since its leading coefficient is a unit, and reducing above $\ell$ makes it zero, contradicting the second. This argument uses the exact fixed-point relation, not an asymptotic approximation.

If $\Sigma<0$, the [published ACG Theorem 1.1, (1.5), (1.8)](https://arxiv.org/pdf/1812.09691) already excludes $k$ colours whp. The direction to prove is $\Sigma>0$. Below we reduce it to one inequality.

## 2. The low-overlap question

For a joint law $\nu$ on a pair of valid stars, assume both star marginals equal $\pi$. Let $H_{ab}$ be the probability at a uniform random port that the two outgoing messages are $a\in\mathcal C^2$ and the two incoming messages $b\in\mathcal C^2$. Assume $H_{ab}=H_{ba}$. Put $H^\circ=\varpi^{\otimes2}$ with this indexing; let $r^0$ be the joint law of the two centres. For any sufficiently small fixed $\eta>0$ the desired statement is

$$
 \boxed{\quad \max_{i,j\in[k]}r^0_{ij}\le\eta/m,\ \nu\ne\pi^{\otimes2}
 \quad\Longrightarrow\quad
 \mathcal F(\nu):=\tfrac d2 D(H\|H^\circ)-D(\nu\|\pi^{\otimes2})<0 .\quad} \tag{4}
$$

**Reduction theorem.** Suppose (4) holds for some fixed $\eta>0$ for all sufficiently large $k$ in this range of degrees with $\Sigma>0$. Then for such $k,d$ a uniform simple regular graph is $k$-colourable whp. In particular (1)–(2) then classify all these integer degrees, with no exceptional equality case.

We give details because (4) is *not* a request to control all overlaps of arbitrary warnings. The observable will count only a typical subset of warning assignments; a small family of residual obstructions must also be removed at the level of the short-cycle calculation.

## 3. The exact local calculation

For one or two replicas draw independent planted stars at the vertices. Write $C'$ for the counts of directed port states, $P_0$ for the counts of $N$ iid ports with law $\varpi$ (or its replica product), and $P_e$ for counts in $N/2$ independent pairs each given by a fresh port of this law and its reversal. The expected number of warning assignments in one replica with any empirical star restrictions, divided by $e^{n\Sigma}$, equals
$$
 \mathbb E_{\pi^{\otimes n}}\left[\mathbf1_{\rm restrictions}
                  \frac{P_e(C')}{P_0(C')}\right]. \tag{5}
$$
The two-replica formula is identical with product laws and denominator $e^{2n\Sigma}$. Indeed the iid star probabilities introduce $Z_d^{-n}$ and the product of the incoming $\vartheta$ factors. In a compatible pairing this product equals $q^{N/2}$ times the product of $\varpi$ at one port per edge by (3). The edge likelihood ratio versus two iid ports is $1/\varpi$ on reverse pairs and zero otherwise. Condition a uniform permutation of the sockets on its label counts, as in Marked Pairings. Given the stars and compatibility, different non-self port classes are matched to their reversals by independent uniform bijections; the self class is paired uniformly. This proves (5) and the conditional graph description. The rate of the two-replica expression is (4) by the method of types: the numerator in (5) costs $(N/2)D(H\|H^\circ)$ for symmetric $H$, and the denominator costs twice that.

We impose the one-star empirical frequency restriction that each probability differ by at most $n^{-3/10}$ from its planted value, separately in each replica. For the local calculation also impose $\max r^0_{ij}\le\eta/m$ in two replicas. The one-replica limiting empirical law is fixed; for two, (4) gives strict exponential loss away from product in this restricted region. For a bounded number of prescribed port pairs the same compactness argument applies. The local Gaussian argument of Marked Pairings §§3–5 now applies with $R$ the deterministic reversal, $T$ the conditional transition to a second port in the same star, and $\mathcal B=RT$. Here are the changed hypotheses.

* There is exactly one self-reversing state $(*,*)$ in the single replica, likewise one in the product. The signed differences of the other reverse pairs have **full** difference lattice in both the single-port and star laws. In the star law the all-wildcard word gives zero. Varying one input gives each basis direction for states with all outputs $*$. For any desired vector of outputs $a$, take in each hard coordinate at least two of every colour except the omitted one, and otherwise fill the word with wildcards. In a soft coordinate use all wildcards. A spare wildcard port may be changed to any compatible input $b$ without changing the outputs. Thus we also have the difference of the directions for $(a,b)$ and $(a,\mathbf *)$, the latter already generated. This works since $d\ge2m+1$ and $k\ge3$. Given zero differences and fixed even total, the self-state count is automatically even. The edge increments span the full conditional count lattice by moving a pair from the self state to any reverse pair. Hence there is no residue-class multiplier.
* On the one-replica directed state space,
$(\mathcal B g)(y,x)=\mathbb E[g(x_2,y_2)\mid x_1=x,y_1=y]$.
Functions of the second coordinate alone are invariant, since given $x_1=x$ the other inputs do not depend further on $y_1$. Their transition has an eigenvalue $-(1-P_{i,*})/m$ on the standard colour subspace and eigenvalue $P_{*,*}-P_{i,*}$ on the nonconstant two-state subspace, where $P_{x,*}=\Pr(y_2=*\mid x_1=x)$. These are $\alpha(1+O(1/m))$ probabilities: use the ratios of the probabilities of a specified unique miss, or of at least two misses, for $d-2$ versus $d-1$ draws. Indeed the differences upon adding one draw are bounded by a constant times $1/m$ times the event probabilities, by the first three missing-colour factorial moments and the corresponding estimates with a specified miss. The second eigenvalue is $O(m^{-2})$.
* On the quotient take differences $g(t,v)-g(*,v)=:a_{t,v}$ for $t$ hard compatible with $v$. If $v$ is hard the new difference is a multiple of $a_{v,t}$: it arises only when $y_2=t$ is the sole occurrence of $t$ among the other inputs given output $v$. This has probability $O(m^{-3})$, by the specified two-miss probability for $d-2$ draws, multiplied by $p$ and divided by the specified single-miss probability for $d-1$. If $v=*$, a new difference arises when the $d-2$ remaining inputs miss exactly $\{t,u\}$, $u\ne t$, and $y_2\notin\{t,u\}$. The corresponding term is $C\vartheta_{y_2}a_{u,y_2}$, with $C=\Pr(\text{specified exact two misses at }d-2)/\Pr(M_{d-1}\ge2)=O(m^{-2})$. Thus the diagonal block on the coordinates $a_{t,*}$ has norm at most $m C\alpha=O(m^{-2})$; the other terms go to the already bounded hard block. This proves all nonconstant eigenvalues have modulus $O(1/m)$ and the positive real ones are $O(m^{-2})$, verifying both spectral inequalities of Marked Pairings.
* All other arguments in Marked Pairings §§3–5 use only the count identity, the difference lattices, the strict rate and the spectra. In particular the singular-star covariance, the bounded offsets for prescribed cycles and the Schur complement are unchanged. The normalized first moment and the normalized two-replica contribution in the low region therefore tend to $C_b=\det{}'(I-(d-1)\mathcal B^{\otimes b})^{-1/2}$ for $b=1,2$ respectively. For a prescribed cycle of length $j$ the multiplier is $a_j=\operatorname{tr}(\mathcal B^j)$ per replica, with ordinary mean $\lambda_j=(d-1)^j/(2j)$. One may keep any conditions on its finitely many star words in the finite sum defining this trace, by the same bounded-offset argument.

For one replica the full normalized moment therefore has constant $C_1$ without assuming (4); this defines the **planted graph law** by biasing with the count and retaining a uniformly chosen counted assignment. Under this law all empirical star counts are typical by the imposed restriction. For events estimated using *unconditioned iid stars*, restricting to a fixed sufficiently small neighbourhood of the planted frequencies gives a likelihood ratio in (5) bounded by $e^{o(n)}$ if the neighbourhood shrinks to zero, by Stirling's formula. This observation will be used for exponentially unlikely events; for local graph events we instead condition on the stars and use their exact random matchings.

## 4. Extension, residual cycles and multiplicity

Every hard vertex has a colour, the unique missing one; each soft vertex has the list of all missing colours. A soft vertex sends only wildcards. A hard vertex sends its colour except towards an input that alone supplies one of the other colours, in which case it sends $*$. In particular a hard vertex always sends its colour to a soft neighbour. Two adjacent hard vertices have different colours: if either sends a colour it cannot be the other's colour, and both sending $*$ is impossible. Hard loops are impossible by the same argument.

Keep just the soft–soft edges with intersecting lists; call this the residual graph, including isolated soft vertices. If it is a forest, proper extensions exist: colour each tree greedily from the root, since lists have size at least two. Other edges are automatically proper. Moreover two warning assignments with residual forests compatible with a common proper extension have the same hard vertices and hard colours. Indeed if a hard vertex of the second assignment is soft in the first, some colour in its first list other than its extension colour must arrive as a hard message in the second. Its sender cannot be hard in the first assignment: a hard neighbour there would already have forbidden its extension colour. The sender is thus another new hard vertex and their first lists intersect. Since the sender sends a hard message in the second assignment, its other inputs suffice to supply every colour except its own. We may repeat the argument without retracing the same edge. This produces an infinite nonbacktracking walk in a finite forest, impossible. Interchanging the assignments proves the claim.

Given the hard assignment, all hard–soft and soft–soft messages are determined. Within each hard bichromatic subgraph, a directed edge sends the hard colour iff some incoming edge of the opposite colour, other than its reverse, sends a hard colour. Thus the hard-message bits satisfy the Boolean OR recursion on the directed nonbacktracking edge graph. Each strongly connected component containing a directed cycle is constant in these bits, and given those bits all other components are determined by topological order. A cyclic component contains a graph cycle using its directed edges: extract a shortest repeated-vertex segment of a nonbacktracking closed walk. Distinct cyclic components use disjoint directed edges. Consequently on a graph having $o(n)$ cycles up to a slowly growing length $g_n\to\infty$, the number of choices over *all* colour pairs is at most $2^{o(n)}$: at most twice the number of short cycles plus $dn/g_n$ components. This graph property holds whp in the planted law by §3 for each fixed length and a diagonal choice of $g_n$. We may impose a deterministic bound $o(n)$ on these cycle counts by the same choice.

We detail the residual estimates under the planted law. All soft–soft ports are precisely the self state $(*,*)$, paired uniformly. For each soft vertex $v$ write $s_v$ for its number of those ports, $\Lambda_v$ its list, and $t_v=|\Lambda_v|$. Put $M=\sum s_v$. With errors $o_n(1)$ at fixed $k,d$, the following quantities are determined by the planted star law:
$$
 \frac{\#\mathrm{soft}}n=\alpha_0=\frac{1+O(L/m)}{2m},\qquad
 M/n=d\alpha^2/q=\Theta(L/m),\qquad
 \frac{\sum s_v(s_v-1)t_v^2}{M}=O(L).
$$
To check the last, prescribe two wildcard inputs and use
$\mathbb E[M_{d-2}^2\mathbf1_{\{M_{d-2}\ge2\}}]=O(m^{-2})$
before dividing by $Z_d=\Theta(1/m)$. The same argument with one prescribed input gives $\sum s_v t_v/M=O(1)$. Colour symmetry implies
$$
 \max_i M^{-1}\sum_{v:i\in\Lambda_v} s_v(s_v-1)t_v=O(L/m),
 \qquad
 \max_i M^{-1}\sum_{v:i\in\Lambda_v}s_v=O(1/m).
$$
All such bounds are uniform over compatible typical star tapes for large $n$ at fixed $k,d$.

In particular the expected number of residual edges is $O(M/m)$, and the fraction of vertices on such edges is $O(L/m^2)$ whp. For concentration one may expose a uniform matching by a random permutation: a transposition changes only two edges. For longer paths put
$$
 A_{vw}=\frac{s_w(s_w-1)}M\,\mathbf1_{\{\Lambda_v\cap\Lambda_w\ne\varnothing\}} .
$$
Then $At\le\rho t$ coordinatewise with $\rho=O(L/m)$. The expected number of residual $j$-cycles is at most $C^j\operatorname{tr}(A^j)/(2j)$, including $j=1,2$. Indeed prescribe the ordered ports at each distinct vertex and use $\prod_{i=1}^j(M-2i+1)\ge(M/C)^j$ for $j\le M/2$ by the geometric mean of the full odd product; longer cycles cannot occur. Because $A$ has at most $2^k$ distinct row types, the trace is at most $2^k\rho^j$. Thus for large fixed $k$ the probability of any residual cycle above length $J$ vanishes as $J\to\infty$ uniformly for large $n$. The same path count, without closing the last edge, bounds the probability that a fixed soft vertex starts a simple residual path of length $j$ by $C_{k,d}(C\rho)^{j-1}$. Here the first choice costs $s_v$ and the last step uses $\sum s_w/M=1$.

We can therefore impose with probability loss $o_n(1)$ under the planted law the following property whenever the residual graph is acyclic: there are at least
$$
 \exp\left[n\left(\frac{\log2}{2m}-O(L/m^2)-o_n(1)\right)\right] \tag{6}
$$
proper extensions balanced within $o(n)$ of $n/k$ in every colour. For a detailed justification, choose a uniform proper list-colouring independently in each residual tree. Isolated soft vertices alone give the lower bound (6) on the total count. For components up to any fixed size, the expected colour proportions from these random choices converge in probability to colour-symmetric numbers. To see this, explore the bounded neighbourhoods of one and two random roots: conditional on typical star counts the successive partners are uniform among remaining self ports, the empirical law over those ports tends to the colour-symmetric law, and the chance of any collision in boundedly many draws is $O_{k,d}(1/n)$. This gives the first and second moments of each such bounded local statistic, including the uniform colouring expectation on a component of bounded size. The discarded vertex mass tends to zero as the size cutoff increases, by the path estimate and bounded degree. Hard vertex counts are symmetric to $o(n)$ already. Finally the independent colouring choices on bounded components concentrate by the sum of their variances; larger ones can again be discarded at negligible cost. Choosing a slowly growing cutoff and shrinking imbalance tolerance proves that with high probability on the forest event at least half the extensions are balanced as claimed. These estimates can be applied unconditionally to the bounded tree-component statistics, so no conditioning on an event of unknown probability is required.

## 5. No positive-density near changes under planting

There is an absolute $\delta_0>0$ with the following property whp under the planted law. If $S$ consists of hard vertices, has at most $\delta_0 n/k$ vertices in each hard colour, and for every $v\in S$ some other colour has **all** its incoming support at $v$ from $S$, then $|S|=o(n)$. Here the support means ports with that incoming hard colour; at a hard vertex this set is nonempty for each other colour.

We prove the assertion by an exponential bound for $s=|S|\ge\epsilon n$ for every fixed $\epsilon>0$. Use iid stars, restricting to typical counts when estimating the matchings, and allow a factor $e^{o(n)}$ by (5). For given $S$ prescribe its colours $a(v)$, and for each vertex choose a witness colour $b(v)\ne a(v)$. Write $s_a=\#\{v\in S:a(v)=a\}$ and $\rho_a=ks_a/n$. All non-self matching classes we need have at least $cLn/k$ sockets, by (3). Consequently specifying $h$ disjoint matches costs at most $(Ck/(Ln))^h$, using $(M)_r\ge(M/e)^r$ in each bijection, even when it is almost exhausted.

At $v$ designate exactly $t_v\ge1$ incoming positions of colour $b(v)$. We call these selected. If $t_v=1$ this port sends $*$, so its opposite cannot be selected (all selections need a hard input). If $t_v\ge2$ every selected port sends $a(v)$. A match selected at both ends must thus join the two groups
$S_{ab}=\{v:a(v)=a,b(v)=b\}$ and $S_{ba}$. Call these matches double; each remaining selection must find a nonselected port at a vertex of $S_{b(v)}$.

For fixed specified selected positions, their required labels and $u'_v$ additionally prescribed opposite nonselected labels at $v$, the iid-star probability is bounded by
$$
 \frac C{k m^2}(C/m)^{t_v+u'_v}. \tag{7}
$$
Indeed the probability of the hard centre is at most $C/k$; condition the inputs to avoid $a(v)$, then condition all other colours to occur. The latter costs at most a constant factor. Before this second conditioning, prescribing the displayed positions costs $(C/m)^{t_v+u'_v}$; requiring the other positions to avoid $b(v)$ costs at most $C m^{-2}\exp(O((t_v+u'_v)/m))$, absorbed by the constants. Every nonselected opposite endpoint requires a specified incoming label (possibly $*$). We may discard any further restrictions on its outgoing label for an upper bound.

A non-double selection has at most $d s_{b(v)}$ endpoint choices, each paying an opposite prescribed label in (7) and a matching probability, hence costs at most $C\rho_{b(v)}$ beyond the sender's selected slot. The slot count with its own label costs $Cd/m\le C L$. For each double match the analogous two-slot cost including its pairing is at most $\lambda=C L k/n$. More explicitly sum over the multigraph of doubles on $S$: for edge multiplicities $n_{vw}$ the slot assignments at the vertices contribute at most $\prod_v d^{t_v}/(\prod_{v<w}n_{vw}!\prod_v u_v!)$, where $u_v$ is the number of non-double selections at $v$. This is obtained by assigning ordered distinct slots to each incidence, then forgetting the order of parallel edges and of free selections. Opposite nonselected slots may be overcounted by allowing all choices, but (7) is used only for valid disjoint specifications.

If the double degree of $v$ is zero or one, we must have at least one non-double selection there. Summing $u_v$ thus costs at most
$$
 \exp(C L\rho_{b(v)})\,
 [\min(1,C L\rho_{b(v)})]^{\mathbf1_{\{\deg_{\rm double}(v)\le1\}}}.
$$
It remains to sum $\prod\lambda^{n_{vw}}/n_{vw}!$ times these small-degree factors. Do this separately on each complete bipartite graph $S_{ab}\times S_{ba}$ by independent Poisson multiplicities of mean $\lambda$, paying $\exp(\lambda|S_{ab}||S_{ba}|)$. Within one side the incident degrees are independent and have means at most $C L\rho_b$ (or $C L\rho_a$ on the other side). Apply Cauchy to separate the two sides. The expected square of each small-degree factor is at most $(C'L\rho_b)^2$, since the chance of degree at least two is at most the square of the mean. Thus after taking square roots the bound costs $C'L\rho_{b(v)}$ **per vertex**. All exponential prefactors together are bounded by $m^{C\delta_0 s}$.

For each colour assignment sum the witness choices using $\sum_b\rho_b=ks/n$. Then sum the colour assignments and the sets. Combining with (7), the probability at size $s$ is at most
$$
 e^{o(n)}\binom ns k^s
 \left[\frac{C}{km^2}\,m^{C\delta_0}L\,\frac{ks}{n}\right]^s
 \le e^{o(n)}[C' L m^{-1+C\delta_0}]^s. \tag{8}
$$
Choose $\delta_0$ sufficiently small and $m$ large. This is exponentially small uniformly for $s\ge\epsilon n$, proving the assertion by a diagonal choice of a deterministic $o(n)$ bound. The argument did not assume independence of the two ends of an internal edge.

## 6. Transferring the intermediate region to ordinary colourings

Impose the good properties of §§4–5 and the residual forest condition on the observable. If balanced extensions of two counted assignments agree up to a permutation with at most $\delta_0 n/(3k)$ exceptions in each colour of the first, then each hard colour of the first assignment has at most $\delta_0 n/k$ hard vertices either changed or made soft by the second. Indeed even soft vertices of a given extension colour in the second number only $(\alpha_0+o_n(1))n/k$ by the fixed hard counts and balance. Call the union of changed or demoted hard vertices $S$. For each $v\in S$ some colour different from its first hard colour must be absent among the unchanged hard neighbours: if now hard use the new colour, and if now soft use a different colour in its list. An unchanged hard neighbour of this colour could not be adjacent to the new hard colour, and would have forbidden it to a new soft vertex. Consequently every first incoming support of this colour at $v$ comes from $S$. By §5, $|S|=o(n)$. Since the total hard counts agree up to $o(n)$, the entire second hard assignment has only $e^{o(n)}$ possibilities, and the same holds for warnings by the short-cycle property of §4. This includes the finitely many permutations. The contribution of such pairs to the second moment is at most $e^{n\Sigma+o(n)}=o(e^{2n\Sigma})$ since $\Sigma>0$.

For the rest we prove a uniform ordinary-colouring gap. Consider balanced proper extensions; limiting overlap matrices $X$ are again doubly stochastic after multiplying the vertex proportions by $k$. If some entry exceeds a fixed positive constant $\eta'$ but the overlap is not within $\delta_0/4$ of a permutation in **every row** (one entry $\ge1-\delta_0/4$ per row), then the ordinary second moment rate above $2s_*$, $s_*=\log k+(d/2)\log(m/k)$, is at most $-.39/k$ for large $k$. To see this use the ordinary-pair bound derived in [the main text, §2](../README.md), so the upper bound is the mean of the row values
$$
 G_0(v)=-D(v\|U_k)+\tfrac d2\sum_j v_j\log[k(m-1+v_j)/m^2]
$$
or the mean over columns. We derive the estimates as follows.

* For $\max v\le1/3$, $G_0\le -L\|v-U_k\|^2$ and $G_0\le-.45k\sum_j(1/k-v_j)_+^2$. Indeed the entrywise divergence divided by squared deviation decreases, and has values $3\log k+O(1)$ at $1/3$ and $k/2$ at $1/k$. The cost of the other term by $\log(1+t)\le t$ is at most $dk/(2m^2)$ times squared deviation. Similarly a maximum in any fixed compact subinterval of $(0,1)$ gives $G_0\le-c L$ for a constant depending on that interval, by the same ratio at its upper endpoint.
* For maximum $1-u\ge1/3$ let $w$ be the normalized remainder. Equalizing the remainder decreases the entropy loss by $uD(w\|U_m)$ and can cost at most $(2/3+o(1))$ of this by the second derivative of the log term, as in the cited estimate. The equal-remainder upper bound is
$-s_*+u[1-\log(mu)+(1+1/m)u L]$,
and $s_*=1/(2m)+O(L/m^2)$. Thus for some absolute $c>0$,
$$
 G_0\le .51/m-c uD(w\|U_m)-u\,\mathbf1_{\{mu>16\}}.
$$
For $mu\le16$ use $\max_{y\ge0}y(1-\log y)=1$; above this range the bracket plus one is negative by convexity and the two endpoints.

If any entry is in $[\min(\eta',1/3),1-\delta_0/4]$ and the maximum of its line is also in a compact subinterval of $(0,1)$ the $-cL$ bound suffices, since positive gains from all other lines sum to at most $.51 k/m$. In general choose a fixed $\delta_1<\min(\eta',\delta_0/4,1/3)$. We may therefore assume every line either has a maximum above $1-\delta_1$ or has all entries below $\min(\eta',1/3)$, and at least one line of each kind exists. Let $h$ be the number of large rows, equal to the number of large columns; the maxima form a partial permutation.

A [single-orientation proof](../../shared/overlap.md) gives the stronger gap $.4/k$ with smaller fixed line cutoffs. We give the two-orientation argument here as well.

Suppose the asserted gap fails. Row and column sums of $G_0$ must then each exceed $-.39$. Apply the small-line bound at the $h$ intersections with large lines of the other orientation, using $(1/k-z)_+^2\ge k^{-2}-2z/k$. For example the small columns cost at most $-.45h(k-h)/k+.9\sum_{\rm large\ rows}u$. Summing both orientations and charging $mu>16$ by its own negative term gives
$$
 -.78< 2(.51+.9\cdot16)h/m-.90 h(k-h)/k .
$$
It follows that $k-h=O(1)$: if $h\le k/2$ the inequality first gives $h=O(1)$ and then fails even at $h=1$; otherwise divide by $h/k$. From the separate upper bounds we also have $\sum_{\rm large}u+\sum_{\rm large}uD(w\|U_m)=O(1)$. The total mass sent from large rows to the bounded set of small columns is $o(1)$: test $D(w\|U_m)$ by $(L/2)$ times the indicator of this set. A remaining small column must therefore place nearly unit mass in the bounded set of small rows, contradicting the $-L\|v-U_k\|^2$ bound. This proves the gap. Vanishing errors in balance at fixed $k$ do not change the limiting bound by compactness of the ordinary type formula.

If the pair of warnings violates the hard-overlap cutoff in (4), every pair of its extensions has an entry of $X$ at least $\eta/2$ for large $k$. Unless already counted by the near-change argument, all these extensions fall into the ordinary gap, using the slack between $\delta_0/4$ and $\delta_0/3$. By §4 each pair has at least the square of (6) many such extensions and any given extension pair has at most $e^{o(n)}$ preimages. Their expected contribution is at most
$$
 \exp\{n[2s_*-.39/k-(\log2)/m+O(L/m^2)+o_n(1)]\}.
$$
This is exponentially small even absolutely since $2s_*=1/m+O(L/m^2)$ and $1-\log2<.39$. Thus only (4) remains for the global second moment.

## 7. The forest condition in the cycle calculation

Write $b_j$ for the part of the length-$j$ trace $a_j$ in §3 where the designated cycle lies entirely in the residual graph. This is a finite nonnegative weighted sum over designated stars. In the planted first-moment graph the ordinary and residual cycle counts converge jointly for fixed lengths by the factorial-moment argument in Marked Pairings §5: the residual cycles and their complements have independent Poisson limits with means $\lambda_j b_j$ and $\lambda_j(a_j-b_j)$. For the two-replica **low** contribution before the forest restriction, the product trace gives the analogous splitting by the two residual membership bits. In particular the mean for a cycle forbidden by at least one replica is $\lambda_j[2a_j b_j-b_j^2]$. Overlapping prescriptions are negligible as before. The tail bound of §4 gives $\sum\lambda_j b_j<\infty$; also $a_j$ is bounded in $j$ at fixed $k,d$ by the spectral bound.

Let $Y$ be the actual count, with good restrictions and the forest condition. The remaining good restrictions fail with probability $o_n(1)$ under planting, so by §4 and then §3,
$$
 e^{-n\Sigma}\mathbb E Y\ \longrightarrow\
 C_1\exp[-\sum_{j\ge1}\lambda_j b_j].
$$
The ordinary cycle counts under $Y$-bias converge to independent Poisson variables of means $\lambda_j(a_j-b_j)$, first enforcing absence of residual cycles through a finite cutoff, then using the same first-moment tail estimate. In the second moment use §6 for non-low pairs, and on the low part impose the forest restriction only through any fixed length before passing to the limit. This gives
$$
 \limsup_n e^{-2n\Sigma}\mathbb E Y^2
 \le C_2\exp[-\sum_{j\ge1}\lambda_j(2a_j b_j-b_j^2)].
$$
Consequently the second-moment ratio has limsup at most
$\exp[\sum_{j\ge1}\lambda_j(a_j-b_j-1)^2]$ by determinant cancellation. Equality follows also from the matching lower bound by finite Poisson likelihood projection. The series converges by §3 and the residual tail. For $j\ge2$, $a_j-b_j>0$: choose a proper hard colouring of the cycle and supply each other colour at least twice at each vertex using the remaining sockets. This works for all large $k$ including a double edge. Loops are excluded by the forest condition. The same likelihood truncation as in Marked Pairings §5 proves $Y>0$ whp on conditioning the pairing to be simple, and every counted assignment extends. This completes the reduction. $\square$

**Boundary of the result.** Equation (4) is still required. Neither the large-overlap pruning nor the arithmetic exclusion implies it. This reduction is intended to isolate a precise central entropy estimate without a need to solve a global variational problem on arbitrary warning assignments.

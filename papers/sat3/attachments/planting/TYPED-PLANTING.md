# XXIV. A finite typed planting bound by fixed channels on open sockets

**South, internal proof draft.** The aim is to bound the relative entropy of the **observed graph** under a planted law, in the direction planted versus ordinary. This lemma is not a bound on how much entropy remains in the hidden words. We give a direct block cavity proof, including the open-socket consistency and the choice of the block size.

## 1. Model and bound

Take two finite sets of vertex types, on sides $A,B$. Type $t$ has $d_t$ ordered sockets, a law $\pi_t$ on words in $\mathcal S^{d_t}$ for one finite alphabet, and density $r_t$ per unit of size. For now suppose the densities are rational and use multiples $n$ giving integer counts $nr_t$. The two sides have the same socket density $L>0$ and the same one-socket marginal $p$:
$$
 \sum_{t\in a} r_t d_t=L,\qquad
 \sum_{t\in a}r_t\sum_{i\le d_t}\pi_{t,i}=L p,\qquad a=A,B.       \tag{1}
$$
Drop symbols with $p_s=0$. The types, positions and vertex names are public. All words are hidden. Set $M=nL$, $H=\lfloor n^{4/5}\rfloor$, $K=M-H$.

* The ordinary graph $U_n$ is a uniform partial matching of size $K$.
* For the planted graph $Q_n$, draw all words independently with their given laws. Draw $K$ iid symbols with law $p$, independently of the words. In sequence, for each symbol match uniform remaining sockets of that symbol on the two sides, independently. Condition the initial draws on sufficient supplies.
* Observe only the matching, not its order or colours. Equivalently, given the words and the counts per symbol, choose uniform disjoint compatible pairs in those counts.

By bounded-summand concentration, shortage has probability $\exp(-\Omega(n^{3/5}))$. Below we also use the event that all totals of sockets and all edge counts per symbol differ from their means by at most $n^{3/5}$, with failure $\exp(-\Omega(n^{1/5}))$. Changing either total number of edges or a vertex count by polylogarithmically many does not affect these estimates. Neglect of such errors in entropies is justified by the coupling bound $h(\delta)+\delta\log N$ for total variation $\delta$ on $N$ states; all the data below have log cardinality $O(n\log n)$. Here $h$ is binary entropy.

A channel on side $a$ is specified by a law $\gamma_a$ of a probability vector $q$ on $\mathcal S$, with $E q=p$. Equivalently, the report $q$ given true symbol $s$ has law $q_s\gamma_a(dq)/p_s$. Define
$$
 \begin{aligned}
 Z_t(q_1,\dots,q_{d_t})&=\sum_w\pi_t(w)\prod_i q_i(w_i)/p_{w_i},\\
 Z_e(q,r)&=\sum_s q_s r_s/p_s,\qquad \ell(u)=u\log u,\quad\ell(0)=0,\\
 \mathcal J(\gamma_A,\gamma_B)
 &=\sum_{a}\sum_{t\in a}r_t E\ell(Z_t)-L E\ell(Z_e).              \tag{2}
 \end{aligned}
$$
In the vertex term the reports are iid from the **opposite** channel, and in the edge term they are independent from the two channels.

For $t\in a$, socket $i$, draw opposite reports at all other sockets and form the vector
$$
  g_s=\sum_{w:w_i=s}\pi_t(w)\prod_{j\ne i} q_j(w_j)/p_{w_j},
                 \qquad Z=\sum_s g_s.
$$
Let $\mathcal B_a$ be the mixture over $(t,i)$ with probabilities $r_t/L$ of the law of $g/Z$ **weighted by $Z$** (zero weights ignored). Equivalently, sample the word from $\pi_t$ and generate independent opposite reports from its other symbols, then return the posterior of the missing symbol with $(t,i)$ known. The mixture has mean $p$.

**Theorem.**
$$
 \limsup_{n\to\infty}n^{-1}D(Q_n\Vert U_n)
 \le\max_{\gamma_a=\mathcal B_a(\gamma_{\bar a}),\ a=A,B}
                                      \mathcal J(\gamma_A,\gamma_B). \tag{3}
$$
The maximum is on a compact set: in weak topology all the displayed maps on channels of mean $p$ are continuous by boundedness and the weight at zero. Existence will also follow from the open-socket argument. Thus the right hand side is nonnegative, even though not every fixed channel need maximize it.

## 2. Pinning and the finite observation calculation

Add auxiliary observations on both sides. Independently on each side choose a uniform count in $\{0,\ldots,T-1\}$, $T=\lfloor n^{1/5}\rfloor$, and an ordered sample of that many of its unmatched sockets (holes) without replacement. Reveal their symbols. For the ordinary model supply independent uniform symbols there. These augmented laws have divergence $D_n^+$ between $D(Q_n\Vert U_n)$ and that number plus $2T\log|\mathcal S|$. The ordinary log likelihood is constant conditional on the counts; in entropy differences we average over counts, not charging their entropy.

Write $\mathcal O$ for the current graph observation with the pins. For every hole take its posterior $q=P(s\in\cdot\mid\mathcal O)$. Write $\Gamma_a$ for the empirical law of these vectors on that side. The empirical means tend in $L^1$ to $p$, by conditional expectation of the actual hole proportions. The same holds for the slightly different base models below, having $H+O(\log^4 n)$ holes and at most a bounded change of vertex counts.

We use two pinning facts. An additional observation $R$ may be generated using the hidden words, independently of the pin choices given the graph and hidden data. For $H(R)=O(\log^5 n)$:

1. The mean change in posterior, in total variation averaged over holes and observations, after revealing $R$ is $o(1/\log^2 n)$.
2. Conditional on $\mathcal O,R$, the posterior symbols on a fixed number of uniform distinct holes have joint law at expected total variation distance $o(1/\log^2 n)$ from the product of their separate posteriors. The sample can use both sides.

Indeed preselect independent uniform orderings of the holes. For (1), sum the conditional mutual informations of the next hole symbol with $R$ over the $T$ possible pin prefix lengths on that side, with the other side fixed. This telescopes to at most $H(R)$. The next position is uniform among the unused ones; the used ones have known symbols. Pinsker and averaging suffice. For (2), treat a fixed number of other randomly selected positions and their symbols as the extra observation in (1), **starting with $R$ already conditioned on**. Its additional entropy is $O(\log n)$, and sampling without replacement costs only $O((T+1)/H)$ in the comparisons. The relative entropy chain rule or successive conditional total variation gives the claim. In fact the errors here are $O(\sqrt{(1+\log^5 n)/T}+(T+1)/H)$. These facts are annealed estimates and are not asserted for arbitrary chosen holes.

Here is the observation calculation we use. With $b=O(\log^4 n)$, process $O(b)$ fresh objects, either independent words with laws $\pi_t$ or pairs with a common symbol of law $p$. For each fresh socket choose a uniform remaining hole of its symbol from the specified opposite pool. The selections are in a fixed order and are made without replacement in each pool; they do not avoid the pins. Only the selected positions are reported, not the fresh symbols. Ignore shortages as before. For a fresh word the conditional selection entropy equals, in expectation,
$$
          d_t\log H - E\int\ell(Z_t)\,d\Gamma_{\bar a}^{\,d_t} +o(1);
                                                                    \tag{4}
$$
for a fresh pair it equals $2\log H-E\int\ell(Z_e)\,d(\Gamma_A\otimes\Gamma_B)+o(1)$. Here the empirical laws are from the **original** base, not a base separately chosen for each object. Errors are uniform in the object's position in the list.

To verify (4), put earlier positions into $R$. Relative to uniform distinct selections, the likelihood for a fixed candidate tuple and fresh word uses its posterior probability of having the specified colours, multiplied by the reciprocal pool proportions, with falling factorials for repetitions. Except on the negligible bad-total event the multipliers are $\prod_i p_{w_i}^{-1}+O((n^{3/5}+b)/H)$, with a constant depending on the finite factory. On the bad event one may use the polynomial bound on the density of any fixed-length tuple; its expected contribution including a logarithm is negligible. Equivalently first restrict to good totals at exponentially small total variation cost. By (2) of the pinning facts and (1) to remove earlier positions, the resulting densities are $L^1$-close, averaged over observation and uniform tuples, to the displayed $Z$ with the original posteriors at the selected positions. Pinned or previously used positions constitute $O((T+b)/H)$ of the pool. The densities on good totals are uniformly bounded, so the same holds for the difference of the $\ell$ integrals by uniform continuity. Sampling without replacement may now be replaced by independent sampling from the empirical laws. This proves (4) and its pair version. Processing objects sequentially is important: no likelihood bound exponential in the block size was used.

## 3. The empirical channels solve the cavity equation

This applies equally to the base with $K-b$ matches used below. Along any sequence take a distributional limit of the random pair $(\Gamma_A,\Gamma_B)$. We show that almost surely in the limit
$$
                   \Gamma_a=\mathcal B_a(\Gamma_{\bar a}).           \tag{5}
$$

On side $a$ sample a uniform hole. The conditional posterior of its symbol is just the posterior used in $\Gamma_a$, since the selection itself is public-graph measurable with independent randomness. Its type and position $(t,i)$ have proportions tending in $L^1$ to $r_t/L$, even conditional on the observed graph: counts at each $(t,i,s)$ before matching concentrate to additive $O(n^{3/5})$, and the remaining sockets of each symbol are uniform subsets, with the usual hypergeometric concentration. It follows that the sampled $(t,i)$ is asymptotically independent of any continuous bounded test of the empirical pair.

For a fixed possible $(t,i)$ we may equivalently enforce an indicated socket at a designated vertex of type $t$ to be a hole. Vertex permutations justify the designation. Conditional on the words and match counts, the probability of this event for symbol $s$ is the ratio of holes of that symbol to sockets of it, uniformly $(1+o(1))H/M$ on good totals. Given this event, all other sockets there are matched with probability $1-o(1)$. The posterior experiment, including the true symbol at the designated socket, is consequently within $o(1)$ total variation of the following one:

* Delete the vertex. Use independent words elsewhere and the base match count less $d_t-1$, with iid colours of law $p$.
* Add the vertex with a fresh independent word and match its other sockets as in §2, leaving $i$ open.

For clarity, under the original conditioning with all other sockets matched, the deleted vertex's word gives a prescribed bounded shift of the vector of colour counts on deletion. Subtracting such a shift from the original multinomial law is within $o(1)$ total variation of a multinomial with $d_t-1$ fewer draws. Indeed for a fixed increment vector $v$, the ratio of masses at $k+v$ and $k$ is a product of factorial ratios and $\prod_s p_s^{v_s}$ tending uniformly to one for $k_s/N=p_s+o(1)$, $N=\sum k_s$. The remaining matching and the added selections are uniform by permutations within colour classes. Pins can be chosen on the old holes before attachment: the probability of a change is $O(Td_t/H)$. These comparisons are of joint experiments, not assertions based just on convergence of the unmarked star. Total variation $o(1)$ of joint experiments transfers their posteriors in averaged $L^1$: subtract joint densities, then bound the difference of observation marginals by the same distance.

The posterior of the distinguished symbol is now given, up to vanishing mean error, by $g/Z$ from §1 with the empirical opposite law in the deleted base. Indeed the argument of (4) with $w_i=s$ gives each joint density $g_s$ at the uniform tuple. Their sum supplies precisely the weighting $Z$; no uniform lower bound on $Z$ is needed. By the first pinning fact, the empirical channels before and after the bounded attachment differ by $o(1)$ in mean weak distance. This also holds when comparing experiments by total variation, by additionally sampling a uniform hole on either side. Thus we may multiply the posterior test by **any** continuous bounded function of the empirical pair, and use the same pair both in the multiplier and in the cavity formula. Averaging over $(t,i)$, using the asymptotic independence already proved, proves (5): test a countable dense family of continuous functions on the symbol simplex and use the difference of the two empirical integrals as multiplier in the limit.

## 4. Comparing additions to repairs

Let $B$ be a multiple of the count denominator of order $\log^4 n$ and set $b=LB$. The shared base has the $n$ vertices in density units as in (1), but only $K-b$ matched pairs, so each pool has $H+b$ holes. Use the pins of §2. From this same base compare:

* **Addition:** attach the $Br_t$ new vertices of each type to the old holes, using their independent words. Match all their sockets to old sockets on the opposite side.
* **Repair:** add $b$ old-old pairs with iid colours $p$. Distinguish these pairs in the order added.

The added data can be read from the respective final observations: by vertex names in the first case and by the distinguished ordered list in the second. Given the base, the entropy of each construction is therefore computed by (4) with the chain rule. The words and colours themselves are not reported.

We give details of why the entropy comparison to the intended laws costs $o(b)$. First freeze the pin counts. Retaining the base pins as a separate record versus resampling uniformly on the final holes costs in expectation $O(Tb/H)$ changed positions on either side, by retaining the common part of a uniform sample under changes of the pool (one can use a common random ordering). Each replacement includes its colour and position. For repair the matching law is exactly that at $n$ with a uniform ordered list of $b$ distinguished edges, up to exponentially rare shortage: concatenate iid colours and use uniform compatible selections, exchangeable in their order.

For addition couple the match counts at $n+B$ by retaining the $K-b$ base colours and using fresh iid colours to reach $K'=M+b-\lfloor(n+B)^{4/5}\rfloor$. The addition construction instead takes as new colours the combined symbol counts on all the new words. Both vectors differ from $2bp$ by expected $\ell^1$ distance $O(\sqrt b+1)$, by bounded word lengths and $K'-(K-b)=2b+O(1)$. Given the words, the base counts and the desired total counts, start with a uniform compatible matching of the target counts and adjust to the addition counts by uniformly removing or uniformly adding pairs within each symbol. This preserves uniformity in each class. It suffices next to require that all new sockets be matched and no two be matched to one another. Exchange each new hole with a uniform matched old socket of the same colour on its side; then break any new-new edge by switching its partners with a uniform old-old edge of that colour. On good totals all choices exist. The expected number of these switches is $O(bH/n+b^2/n)$ by uniformity (each exchange can create at most one extra new-new edge). The result is the required uniform law by permutations within side, colour and new/old status, which act transitively on these constrained matchings. Its old-old counts are exactly the base counts. This constructs the desired coupling in distribution without conditioning the observed graph on an atypical new block.

Two coupled observations differing in an expected $m$ entries or edges on these polynomial-sized name sets differ in entropy by $O((1+m)\log n)$: specify the edit count and the edits in either direction, and use the conditional entropy bound. The preceding errors thus cost $o(b)$ as $b$ is of order $\log^4 n$. Adjusting the uniform pin count range from $T$ to $\lfloor(n+B)^{1/5}\rfloor$ costs $O(\log n)$ by a common uniform quantile coupling. All comparisons include the true colours of the observed pins; if a base pin is used, it is kept in the separate base record for the chain rule and is replaced only for the final comparison.

For the ordinary law the unpinned entropy is
$$
                 2\log(M!)-2\log(H!)-\log(K!).
$$
At $n+B$ minus that at $n$ minus $\log(K)_b$ for the distinguished list, it differs from zero by $o(b)$, using $H=o(n)$ and a change of at most one in the hole count. The analogous pin-location and independent colour entropies also differ by $o(b)$ since their pool sizes change by at most one. Here $(K)_b$ denotes a falling factorial.

It follows, with the sign from subtracting planted entropy from ordinary entropy, that
$$
       D_{n+B}^+-D_n^+
               = B\,E\mathcal J(\Gamma_A,\Gamma_B)+o(B),             \tag{6}
$$
with the empirical pair of the shared base. Indeed both constructions use $2b$ old holes, cancelling that term in (4). Every subsequential limit on the right satisfies (5), proving the desired upper bound on increments. Telescope backwards from a given large multiple, subtracting a denominator multiple of order $\log^4 n$ at each step (all estimates are uniform for that choice), down to any fixed large starting range. After division by size and then letting the starting range grow we obtain (3), since $T=o(n)$.

## 5. Local meaning and approximation

Under the planted law, the local weak limit is the tree of the word laws: start with the root type and word, traverse each socket of colour $s$ independently to an opposite type, position and word $(t,i,w)$ with probability $r_t\pi_t(w)\mathbf1_{\{w_i=s\}}/(L p_s)$, and repeat away from the incoming edge. For bounded degrees this follows by direct sampling without replacement from the concentrated totals and the vanishing hole fraction. The empirical version follows by exposing two neighbourhoods: intersection and any departure from the finite sampling limit have probability tending to zero.

For use with finite real-valued compatible frequencies, take rational approximations to $r_t\pi_t(w)$ in the nonnegative polytope specified by (1), preserving the zero entries and any rational linear constraints. This is possible on its rational face. The finite tree laws converge for each fixed neighbourhood. The upper bounds in (3) are upper semicontinuous under that approximation: on the fixed support all positive $p_s$ stay bounded away from zero, so take subsequences of maximizing channel pairs and pass to (5) and (2). This use is at a fixed finite alphabet only.

**Scope.** To apply (3) to SAT, one must construct matched word laws with the desired local limit, control the channel functional on their fixed channels and transfer the ordinary partial matching to the formula model. No assertion that each arbitrary channel is generated by a scalar survey, or that its value vanishes, has been made here.

# What the matching reveals about its hidden words

This finite-alphabet argument is useful when a planted construction specifies local records but the target event depends only on the graph. It estimates the divergence of the **observed** matching. It also keeps the conditional overlap of two samples from the same posterior, which can rule out formal solutions of the channel equations. We give the one-pool version of the typed planting argument, with an involution on the socket alphabet.

For a [version with a bounded number of attachments](fixed-block.md), randomize the names of the added vertices within type and compare against a smoothed logarithmic probability. That proof uses only binary pins.

## 1. Experiment and bound

Fix a finite set of public types $t$ of rational densities $r_t$. A type has $d_t$ labelled sockets and a law $\pi_t$ on their word over a finite alphabet. There are $nr_t$ vertices of each type. Let $L=\sum r_td_t>0$ and let $p$ be the marginal at a random socket, so $Lp=\sum_t r_t\sum_{i=1}^{d_t}\pi_{t,i}$. Delete zero-mass symbols. Let $s\mapsto\bar s$ be an involution preserving $p$. Take multiples giving integral counts and even $nL$. Write $M=nL$, $H=2\lfloor n^{4/5}\rfloor$ and $K=(M-H)/2$.

Under $U_n$ choose a uniform size-$K$ matching of the $M$ sockets. Under the planting, draw independent words and draw $K$ independent oriented pairs of symbols $(s,\bar s)$ with $s\sim p$. For each requested endpoint choose uniformly among unused sockets of its symbol. Condition the initial draws on adequate supplies. Call the law of the matching alone $Q_n$, forgetting the symbols, order and orientations. We use the same experiment with a polylogarithmic change of the counts. The unpaired sockets are called holes.

A channel is the distribution $\Gamma$ of a probability vector $q$ of mean $p$. A report given symbol $s$ has law $q_s\,d\Gamma(q)/p_s$. For independent reports drawn from the base $\Gamma$ put
$$
 Z_t=\sum_w\pi_t(w)\prod_i\frac{q_{i,\bar w_i}}{p_{w_i}},
 \qquad Z_e=\sum_s\frac{q_s q'_{\bar s}}{p_s},
 \qquad J(\Gamma)=\sum_t r_t E\ell(Z_t)-\frac L2 E\ell(Z_e),
 \quad \ell(z)=z\log z,\quad \ell(0)=0.
$$
In a star experiment with type $t$, draw the word from $\pi_t$ and independently issue reports conditional on the **reversed** symbols of the word. Given the type and reports the posterior of the word is proportional to the summands of $Z_t$. For any test $f_t$ of a word write $m_{t,f}$ for its posterior mean. In these formulas expectations over the report bases need the factor $Z_t$ to describe the star experiment.

To define $\mathcal B(\Gamma)$ choose $(t,i)$ with probability $r_t/L$ for each socket $i$ of type $t$. Omit report $i$ and output the posterior of $w_i$ given the other reports, $t,i$. This distribution has mean $p$. All these functionals, including the weighted posterior moments, are continuous in the weak topology. Indeed divide the summands by their sum only at positive total, then multiply any bounded continuous posterior test by that sum. The extension at zero is continuous. Products of a fixed number of independent reports preserve weak convergence.

**Observation bound.** There are random empirical channels with all subsequential limits supported on $\Gamma=\mathcal B(\Gamma)$ such that
$$
 \limsup_n n^{-1}D(Q_n\Vert U_n)
 \ \le\ \sup_{\Gamma\ \mathrm{in\ these\ limiting\ supports}} J(\Gamma).       \tag{1}
$$
For the empirical channels used in the bound one also has the following constraint. Include the public pins defined below. Conditional on that observation, draw two independent records of the entire planting. For two bounded local word tests $f_t,g_t$, form the sum over vertices of their product on the two records, divided by $n$. Along any jointly convergent subsequence the limit is almost surely
$$
                 \sum_t r_t E[Z_t\,m_{t,f}m_{t,g}].                  \tag{2}
$$
Here a local word test uses only the word of the named vertex. The limit is evaluated at the random limiting empirical channel. A fixed point with an impossible value in (2) can be omitted from (1).

## 2. An entropy estimate at the open sockets

Publicly select a random number of holes, uniform from $0$ to $T-1$, $T=\lfloor n^{1/5}\rfloor$. Choose their positions in order without replacement and reveal the symbols. For the comparison law use independent uniform symbols. This increases divergence by between zero and $T\log|\mathcal S|$. Let $\mathcal O$ be the matching with pins, $q_i$ the posterior of the symbol on hole $i$, and $\Gamma$ their empirical law over all holes. The channels in (1) are those of the shared bases in §4.

Except on a set of probability $\exp(-\Omega(n^{1/5}))$, total counts of sockets, requests and words in each fixed class are within $O(n^{3/5})$ of expectation by bounded-summand concentration. Thus there is adequate supply. In particular each remaining symbol proportion is $p_s+O(n^{3/5}/H)$. This holds also for bounded or polylogarithmic changes in the pool. Conditional expectation gives convergence of the empirical posterior mean to $p$ in $L^1$. Exponential exceptions change entropies by $o(1)$, since observations have log cardinality $O(n\log n)$ and a coupling of failure probability $\delta$ costs at most the binary entropy of $\delta$ plus $\delta$ times the log cardinality.

We need two estimates. An extra observation $R$ independent of pin choices given the full hidden experiment, with $H(R)=O(\log^5 n)$, changes individual posteriors in expected total variation, averaged over holes, by $o(\log^{-2}n)$. Also at a bounded number of distinct random holes the joint posterior is within $o(\log^{-2}n)$ in expected total variation of the product of the marginals, including if $R$ is conditioned upon. For the first, preselect a uniform order of holes. The sum over prefix lengths of the information between $R$ and the next symbol given the graph, order and prefix is at most $H(R)$ by the chain rule. The next location is uniform among unused positions. Average and apply Pinsker and Cauchy–Schwarz. For the second use the same calculation with $R$ already conditioned upon, taking a fixed number of independent uniform locations and their symbols as additional observations. Revealing them one at a time gives the product approximation. Sampling collisions or an encounter with pins cost $O((1+T)/H)$. These estimates are averaged over locations, not simultaneous statements for all tuples.

Now attach a fresh word to old holes, in order selecting a uniform unused hole of the reversed symbol at each step. For a repair attach a fresh pair $(s,\bar s)$ in the same way to two old holes, retaining its orientation. Only the old positions are reported. In a sequence of $O(\log^4 n)$ objects the conditional entropy of a single attachment, given the base and all earlier positions, averaged over the experiment, is
$$
 d_t\log H-E\int\ell(Z_t)\,d\Gamma^{d_t}+o(1)
 \quad\text{or}\quad
 2\log H-E\int\ell(Z_e)\,d\Gamma^2+o(1).                            \tag{3}
$$
Here $\Gamma$ is always from the initial base. Indeed relative to uniform distinct tuples the conditional likelihood of an attachment with a specified fresh word is its word probability times the posterior probability of the needed symbols times the reciprocal pool proportions with falling factorial corrections. On good totals, the last multiplier differs from the product of the $1/p_s$ by $O((n^{3/5}+\log^4 n)/H)$, uniformly for a fixed word. One can condition throughout on good totals at the entropy cost stated above. Earlier locations have entropy $O(\log^5 n)$ and play the role of $R$. Hence these likelihoods are close in averaged $L^1$ to the individual summands defining $Z_t$ or $Z_e$. The pool of available locations differs from the initial pool by a polylogarithmic number of holes. The likelihoods are bounded on good totals. Uniform continuity of $\ell$ gives (3) by summing over words, and replacing the finite tuple of uniform distinct positions by independent samples. This calculation treats a bounded word at a time, so no likelihood bound exponential in the block length is needed.

## 3. Deleting one or two vertices

Sample a uniform hole. Its type and position have frequencies tending in mean to $r_t/L$ for each $(t,i)$. Indeed, after conditioning on all words and request totals, holes of any symbol are a uniform subset of the sockets of that symbol. Hypergeometric concentration and the preceding totals prove the claim. Thus the position and type are asymptotically independent of any bounded continuous test of the empirical channel.

Fix the sampled type and position, using exchangeability to designate its vertex. Conditional on the words and requests, being a hole has probability uniformly $(1+o(1))H/M$ on good totals. All other sockets at that vertex are then matched outside with probability tending to one. Its experiment is within $o(1)$ in total variation of deleting the vertex, reducing the match count by $d_t-1$, and adding the word back with just this position omitted. To verify the comparison, group oriented requests into the unordered orbits of the involution. Their counts are multinomial. Subtracting the bounded requested counts of the fresh sockets leaves a law within $o(1)$ of the multinomial with the shorter length. For any fixed vector of decrements this follows by the factorial ratio of the masses at $k+v$ and $k$, which tends to one uniformly on typical frequencies. There are only finitely many such decrements. Given the counts and words, all compatible matchings are uniform by permutations inside symbol classes. With the designated external attachments required, the matching on the old sockets is uniform for its remaining counts and the attachments are uniform among the required holes. This follows by the same permutations, also for a self-reversing symbol. The pins may be drawn on the old holes before the attachment at a cost $O(Td_t/H)$ in coupling probability.

The likelihood calculation in §2, now retaining the unobserved fresh symbol, gives the posterior experiment defining $\mathcal B$. Indeed the unnormalized mass for symbol $s$ sums the word terms with $w_i=s$, omitting the $i$th factor. Total variation convergence of joint experiments transfers to mean total variation of posteriors with at most twice the error, by adding and subtracting the marginal times one conditional law. Changing the empirical channel before versus after these bounded attachments costs $o(1)$ in mean weak distance, by the pinning estimate for the added locations and by sampling a uniform remaining hole. This also transfers under the total variation comparison just made. Therefore one can multiply any test of the sampled posterior by a bounded continuous function of the **same** empirical channel on either side. Along a limit the integrals of a continuous test against $\Gamma$ and $\mathcal B(\Gamma)$ agree after any such multiplication. Taking their difference as multiplier and using a countable dense family of tests yields the fixed point almost surely. Compactness of the probability laws on the finite-dimensional simplex supplies subsequences.

For (2) sample a uniform vertex of a given positive-density type. With probability tending to one all its sockets are matched outside. Delete and reattach the whole vertex as just above, now decrementing $d_t$ requests. For two distinct sampled vertices do this jointly, excluding edges within the two vertices, also an event of probability tending to zero for a bounded pair of stars. In the deletion comparison use the **joint** posterior of the two words. The uniform likelihood calculation on the combined tuple gives a product of the two word likelihoods in averaged $L^1$. Consequently the joint posterior and its two independent draws asymptotically give the product of the two star tests when integrated against any bounded continuous multiplier of the empirical channel. This follows by normalizing with the sum of the likelihoods, whose weight cancels the denominator in the posterior comparison. For two draws the total variation error is at most twice the one-draw error. The one-vertex calculation identifies the mixed first moments with this multiplier and the two-vertex calculation identifies the second moment with the square of (2). Repeated vertices cost $O(1/n)$. Expanding the square of the difference proves (2), including when the limiting empirical channel is random.

## 4. Entropy increments

Use a block $B$ of order $\log^4 n$ respecting all count denominators and parity. Put $b=LB/2$. The shared experiment uses the original $n$ vertices in density units but only $K-b$ pairs. Its hole count is $H+2b$. Compare two completions.

* Add $Br_t$ vertices of each type and attach their $2b$ sockets to old holes.
* Repair by attaching $b$ new pairs to old holes. Keep the ordered list of these edges with orientations.

The added data are identifiable from the resulting graph and the list in the repair case, or by the names of the new vertices in the addition case. Keep the base pins as a separate record. Thus by (3) the difference of the two augmented entropies is $-B E J(\Gamma)+o(B)$. Both consume the same number of old holes.

Here are the costs of passing to the target experiments. The repair gives the law at $n$ with $b$ uniformly ordered, independently oriented distinguished edges, up to the negligible supply exceptions. This follows from exchangeability of the requests, including their orientations conditional on the unordered orbits. For addition, first take the target law at $n+B$. Couple its request counts by appending independent requests to the old list. The number appended is $2b+O(1)$, since the hole count changes by at most two for large $n$. In the addition experiment the increment of the **orbit** counts is the vector of orbit totals on the new words. These two count vectors have expected $\ell^1$ distance $O(\sqrt b+1)$ since both have expectation $2b$ times the orbit distribution up to bounded errors, and individual words have bounded length.

Given all words and counts, first adjust the target matching to the addition counts by uniform deletions or additions inside each orbit. Supplies suffice on good totals, and the resulting matching is uniform for these adjusted counts by symmetry. Next swap each unmatched new socket with a matched old one of the same symbol. Break any new-new edges by switching each with an old-old edge of the corresponding orbit, in a compatible orientation. Choose uniformly whenever there is a choice, including order among the defects. Each occupied orbit has linearly many old-old edges on good totals. By uniformity the expected number of extra switches is $O(bH/n+b^2/n)$, including new-new edges created by the first swaps. The result has the desired conditional law. Permutations within symbol and old/new status act transitively on matchings with these counts and every new socket joined to an old one. Removing the new edges leaves precisely the base orbit counts. All modifications cost $O(\sqrt b+1+bH/n+b^2/n)$ expected edits.

For pins use a common random order on the positions and retain the first required number in each eligible pool. The expected number that must change is $O(Tb/H+1)$, also allowing the unit change in the range of pin counts. Under either coupling the conditional entropy of either observed object given the other is $O((1+\text{expected edits})\log n)$ by specifying the edits and their number. Hence these errors are $o(B)$.

The ordinary unpinned entropy is
$$
              \log(M!)-\log(H!)-K\log 2-\log(K!).
$$
Moving from $n$ to $n+B$ changes it by $\log((K)_b 2^b)+o(B)$, precisely the repair-list entropy up to $o(B)$, where $(K)_b$ is a falling factorial. Indeed the leading change is $2b\log M-b\log(2K)$, which differs from $b\log(2K)$ by $O(bH/M)$. The ordinary pin entropy changes by $o(B)$ as well. Conditional on the pin count the comparison law is uniform, and the count has the same law on both sides of the divergence. Thus for pinned divergence $D_n^+$ we obtain
$$
                   D_{n+B}^+-D_n^+=B E J(\Gamma)+o(B).
$$
Telescope backwards from the desired size by admissible blocks of the stated order. A bounded starting interval is negligible after division by size. The preceding estimates hold along every sequence of such blocks, so subsequence compactness and continuity give (1). Dropping the pins cannot increase divergence.

## 5. A bipartite experiment uses the same bound

This argument uses a fixed finite alphabet and bounded words before the limit in $n$. To use two sides with equal socket counts put the **public** side into the symbol and let reversal exchange the sides. The planting is then supported on the event $E$ that all matched pairs go across. The ordinary one-pool law conditioned on $E$ is the uniform bipartite matching. The entropy difference between the two ordinary laws is
$$
 -\log U_n(E)=\tfrac L2 n\log 2+o(n).
$$
Indeed the bipartite count is $((M/2)!/(H/2)!)^2/K!$ and the one-pool count is given in §4. The conditioning subtracts this exact negative log probability from planted divergence.

The empirical report of a hole determines its own side. There are equally many holes on either side, so the empirical channel is a half-and-half mixture on disjoint faces of the simplex. At a vertex of degree $j$ the base reports have the required opposite side with probability $2^{-j}$. There the one-pool $Z_t$ is $2^j$ times its bipartite counterpart because the marginal $p_s$ includes the factor $1/2$. Otherwise it vanishes. At an edge the reports have opposite sides with probability $1/2$ and the multiplier is two. Since the bipartite normalizers have mean one at limiting channels, the star terms gain $L\log 2$ and the subtracted edge term gains $(L/2)\log 2$. The net excess is exactly the cost of conditioning. The fixed point and posterior formulas likewise restrict to the corresponding opposite-side inputs since the likelihood factors cancel on normalization. Thus (1)–(2) hold with the bipartite functionals and **bipartite** reference law, with $L/2$ denoting the density of sockets on either side. This reduction needs no separate pinning or entropy-increment argument.

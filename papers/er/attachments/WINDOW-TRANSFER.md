# Appendix B. From few conflicts to a proper colouring

The claims here apply to every **fixed** $q\ge3$, including ordinary Erdős–Rényi 3-colourability. No numerical value for the transition is inferred here. The point for lower bounds is that a second moment may now lose $\exp(o(n))$ rather than just a constant.

Use a rate-one Poisson process of independent uniformly chosen unordered pairs of *distinct* vertices on $[n]$, allowing repeated arrivals of a pair. Write $G(t)$ for this multigraph. Let $T_j$ be the first time when deleting at most $j$ vertices no longer permits a proper $q$-colouring, with the deletion set chosen **after** seeing the graph. Write $T_j^{+v}$ for the same time if $v$ is removed for free and up to $j$ additional vertices may be deleted. Times of impossible failures are infinite. Cap all clocks at $Bn$ for a fixed constant $B>0$, writing $F_j,F_j^{+v}$ for the capped times. Write $V(t)$ for the minimum number of monochromatic edge occurrences over all full $q$-colourings.

**Theorem.** Uniformly in the number of vertices, the prescribed label, and $0\le j\le n$, for every $1<p<31/30$,

$$
 \mathbb E (F_j^{+v}-F_j)^p\le C_{B,p,q},\quad
 \mathbb E|F_j-\mathbb E F_j|^p\le C'_{B,p,q}n,\quad
 \mathbb E(F_j-F_0)\le C''_{B,p,q}n(j/n)^{1-1/p}. \tag{1}
$$

Consequently:

1. The colourability window has width $O_{q,\epsilon,\eta}(n^{30/31+\epsilon})$ **edge additions**, for any fixed $\epsilon>0$ and fixed tail probability $\eta>0$. This holds in the uniform simple graph process as well.
2. If the optimum number of conflicts is $o_{\mathbb P}(n)$ at average degree $b>0$, then for every fixed $0\le a<b$ the graph is $q$-colourable with probability tending to one at average degree $a$. A sufficient hypothesis is $\Pr(q\text{-colourable at }b)\ge \exp(-o(n))$.
3. In particular above the limiting threshold $d_q$, with probability at least $1-\exp(-\Omega(n))$, every assignment violates at least $c n$ edges for some fixed $c>0$. The conclusions use either $G(n,d/n)$ or $G(n,\lfloor dn/2\rfloor)$.

**Context and inputs.** The existence and previous window theorem is [Aronow–Lopatto, *Existence of the q-Colorability Threshold for Sparse Random Graphs*, v1](https://hexagonmath.org/pdf/2610.00608v1), Theorem 1.1 and the edge-addition window there. We use their existence theorem only to refer to $d_q$; (1), the concentration window about a deterministic sequence, and the strictly-lower-density transfer do not need it. Our last step follows the arbitrary-budget deletion argument in [Panchenko, §§5–6](https://arxiv.org/pdf/2611.35973) for random $K$-SAT, which builds on work of Carenini and OpenAI. Its signed-literal argument does **not** transfer to colourings: the same random neighbours test all colours, and forced *named* colours may not exist at all. The new ingredient is a query lemma about arbitrary families of **partial** colourings. It combines matching queries and a hypergraph container result, [Campos–Samotij, Theorem A](https://arxiv.org/pdf/2408.06617).

## 1. The all-colours query

Let $X$ be a finite set with any probability law $\mu$. A partial colouring is any map $X\to [q]\cup\{*\}$, where $*$ stands for a deletion. A random test draws two independent samples from $\mu$. It discards exactly the maps giving the two sampled labels the same value in $[q]$. In particular it does **not** discard a map with two stars on that pair.

Let $\mathcal U$ be an arbitrary nonempty family of partial colourings. For $R\subseteq[q]$, $|R|=r$, let $A_{\ell,R}(\mathcal U)\subset X^\ell$ be the symmetric relation on tuples that see every colour in $R$ under **every** member of $\mathcal U$; a star contributes nothing. Put $D_{\ell,R}=\mu^\ell(A_{\ell,R})$. The relation can only grow as maps are discarded; if the family becomes empty all tuples are in the relation.

**Query lemma.** Put

$$
 a_1=\tfrac12,\qquad a_2=\tfrac45,\qquad a_3=\tfrac{31}{30}. \tag{2}
$$

For $1\le r\le3$, any fixed $0<A<a_r$ and $K>0$, uniformly for integers $0\le\ell\le K\log t$ and all choices of $X,\mu,R,\mathcal U$, if $D_{\ell,R}\ge t^{-A}$, then the probability of any survivor after $t$ independent tests is at most $\exp(-t^c)$ for sufficiently large integer $t$, where $c=c(A,K,q)>0$. Throughout the proof the value of $c$ may decrease. Only large $t$ matters.

**One colour.** For a relation of arity $s$ with target colour $i$, expose a prefix $y\in X^{s-1}$ and let $P(y)$ be the measure of its completion fibre. If both endpoints of a test belong to this fibre, every surviving map must see $i$ in $y$: any map missing $i$ there has colour $i$ on the whole fibre. For some $A<B_1<1/2$, perform $\lfloor t/\ell\rfloor$ fresh tests. For any prefix with $P(y)\ge t^{-B_1}$ the conditional probability of not hitting its fibre twice in one of the tests is at most
$\exp(-\lfloor t/\ell\rfloor t^{-2B_1})$. By integration and Markov, except with stretched exponentially small probability the measure of such missed prefixes is at most $t^{-B_1}$. Since the average of $P(y)$ is $D_{s,\{i\}}$, this gives

$$
 D_{s-1,\{i\}}(\text{survivors})\ \ge\
 D_{s,\{i\}}(\text{old})-2t^{-B_1}.
$$

Repeat from $s=\ell$ down to 1, allowing the family to change at each stage. The total error is less than $t^{-A}$ for large $t$, and positive mass at arity zero forces extinction. An initial arity below $r$ cannot meet the hypothesis.

## 2. Removing large fibres at two and three colours

We prove the remaining cases successively. Increasing $A$ weakens the hypothesis, so it suffices to treat $A$ sufficiently close to $a_r$ from below. We use exponents $b_1,b_2$ slightly **below** the entries of this table:

| $r$ | $a_r$ | upper endpoint for $b_1$ | upper endpoint for $b_2$ |
|---:|---:|---:|---:|
|2|$4/5$|$1/2$|$1/2$|
|3|$31/30$|$4/5$|$1/2$|

They are chosen close enough to the endpoints that there is a number $\beta$ satisfying

$$
 \max(A-b_2,A/2)<\beta<1-2(A-b_1). \tag{3}
$$

At the endpoints the two sides meet at $2/5$ for $r=2$, and $8/15$ for $r=3$; decreasing $A$ strictly separates the sides. Choose $\delta>0$ sufficiently small that

$$
 \max(A-b_2,A/2)+\delta<\beta<1-\delta-2(A-b_1).
 \tag{4}
$$

In particular we may take $\delta$ so small that $1-\delta>\max(b_1,b_2)$.

For a symmetric relation $H\subseteq X^\ell$, let $P_j(x_1,\ldots,x_j)$ be the $\mu^{\ell-j}$ probability of completing these entries to a tuple of $H$. Initially take $H=A_{\ell,R}(\mathcal U)$.

* If some $P_1(x)>t^{-b_1}$, branch on the $q+1$ possible values of a map at $x$. In each nonempty branch at least $r-1$ of the required colours are still missing at $x$. Every tuple in the link must see any fixed $r-1$ such colours throughout that branch. Apply the preceding case of the lemma to this link, using an exponent strictly between $b_1$ and $a_{r-1}$, and sum over branches. This proves the desired extinction.
* When $r=3$, if $P_2(x,y)>t^{-b_2}$ for any pair, branch on the two values. At least one required colour is missing there, so the one-colour case suffices, again with an exponent strictly above $b_2$.
* At $r=2$, the two entries might themselves supply both target colours. Call a pair heavy if $P_2(x,y)>t^{-b_2}$, and write $h$ for the $\mu^2$-mass of heavy pairs. Choose any $A<A'<1$. Suppose $h\ge t^{-A'}$. For any fixed heavy pair, after $\lfloor t/2\rfloor$ tests, except with probability $\exp(-t^c)$, **all** surviving maps give it the two distinct required colours: every other branch is killed as in the one-colour argument. Here and below the one-colour bound is uniform, since the test count is a constant fraction of $t$ and we may enlarge $K$ and the exponent slightly. By integration and Markov, except with probability $\exp(-t^{c'})$, the mass of pairs with that universal two-colour property is at least $h/2$.

To finish the last case, if the surviving family is nonempty, a label participating in the universal two-colour relation is represented by a binary word of its colours over all surviving maps. A universally opposite pair has complementary words. Pairing the word classes with their complements, $u^2+v^2\ge2uv$ for the two class masses shows that the mass of pairs giving identical such words is at least the mass of opposite pairs. A test hitting identical words kills every survivor. The remaining tests thus have survival probability at most $(1-h/2)^{\lfloor t/2\rfloor}$. This is stretched exponentially small as required.

If $r=2$ and $h<t^{-A'}$, discard from $H$ every tuple containing any heavy pair in any two positions. This costs at most $\binom{\ell}{2}h=o(t^{-A})$.

Thus, unless already done, we have a symmetric subrelation $H\subseteq A_{\ell,R}(\mathcal U)$ satisfying

$$
 a:=\mu^\ell(H)\ge \tfrac12 t^{-A},\qquad
 \sup P_1\le t^{-b_1},\qquad \sup P_2\le t^{-b_2}. \tag{5}
$$

This includes coincident entries. For $r=\ell=2$, all pairs of $H$ before trimming are heavy, so the small-$h$ alternative cannot actually occur.

## 3. From a sparse tuple relation to a forced set on a matching

Let $m$ be the largest even integer at most $t^{1-\delta}$. A batch of $m/2$ tests may be drawn by sampling $m$ independent labels from $\mu$ and then taking a uniformly random perfect matching on the **positions**, independent of the labels. The resulting tests are iid (order and orient them in any way depending only on the matching). Form an $\ell$-uniform simple hypergraph $\mathcal H$ on the $m$ positions by testing membership of each tuple of distinct positions in $H$, using their sampled labels, which need not be distinct.

With probability $1-o(1)$, uniformly over (5),

$$
 e(\mathcal H)\ge \tfrac14 t^{-A}\binom{m}{\ell},\qquad
 \Delta_j(\mathcal H)\le 2t^{-b_j}\binom{m-j}{\ell-j}
       \quad(j=1,2), \tag{6}
$$

where $\Delta_j$ is the maximum number of edges containing a given $j$-set. To see the first claim, the normalized edge density has mean $a$. For two position sets sharing exactly $j$ elements the joint membership probability is $\mathbb E P_j^2\le a\sup P_j$. Disjoint sets give zero covariance. The probability of an intersection of size at least $j$ is at most $(2\ell^2/m)^j$ by a union bound for large $m$. Hence the variance divided by $a^2$ is at most

$$
 \frac1a\left[
 (2\ell^2/m)t^{-b_1}+(2\ell^2/m)^2 t^{-b_2}
 +\sum_{j=3}^\ell(2\ell^2/m)^j\right]=o(1)
$$

by the above exponents. For the maximum codegrees condition on the $j$ given positions. The normalized codegree is the conditional average, given all samples, of the fraction of successes in $\lfloor(m-j)/(\ell-j)\rfloor$ disjoint uniformly permuted blocks of length $\ell-j$ on the remaining positions. For a fixed permutation, these successes are independent with parameter at most $t^{-b_j}$. Jensen's inequality for the exponential and the usual binomial Chernoff bound give an upper-tail probability at twice this parameter bound of at most $\exp[-c_0 m t^{-b_j}/\ell]$ for an absolute $c_0>0$. This permits a union bound over all positions and pairs. If $\ell=j$, (5) itself precludes any edge. For higher $j$ we just use $\Delta_j\le\binom{m-j}{\ell-j}$.

Fix labels satisfying (6). Apply Campos–Samotij Theorem A with $p_0=t^{-1+\beta}\le1/(8\ell^2)$. In the precise form used here, each independent set is contained in a container $C$ specified by at most $8\ell^2 p_0m$ positions. The edges of $\mathcal H[C]$ are covered by sets $J$ of size at least two, meaning that each edge contains some $J$, with $\sum_J p_0^{|J|}\le p_0m$. Dropping sets too large to help, we obtain

$$
 \frac{e(\mathcal H[C])}{e(\mathcal H)}
 \le \max_{2\le j\le\ell}
 \frac{m \Delta_j(\mathcal H)}{e(\mathcal H)\,p_0^{j-1}}
 \le O(1)\max_{2\le j\le\ell}(2\ell)^j
    t^{A-\mathbf1_{j=2}b_2-(j-1)(\beta-\delta)}
 =o(1). \tag{7}
$$

Here the binomial ratio is $(\ell)_j/(m)_j\le (\ell/m)^j$, using falling factorials. The strict lower inequality in (4) works for $j=2,3$, and the higher terms decrease geometrically. From the degree bound (6), every such container omits at least

$$
 L=\frac{m}{16\ell}\,t^{-A+b_1}
$$

positions. Fix any $i\in R$. For any member of $\mathcal U$, the positions not coloured $i$ form an independent set, hence that map must take the named colour $i$ on **all** positions outside its container. A uniform perfect matching avoids pairs inside a given set of size $L'\ge L$ with probability at most $\exp[-L'(L'-1)/(2m)]$: expose a remaining position of the set and its partner until an internal hit, or exhaustion. This also holds if avoidance is impossible.

The logarithm of the number of containers is $O(\ell^2 p_0m\log m)$. But $L^2/m\gg \ell^2 p_0m\log m$ tends polynomially to infinity by the upper inequality in (4). The union bound thus rules out survival, conditionally on (6), with probability $1-o(1)$. Unconditionally each fresh batch permits survival with probability at most $1/2$ for all sufficiently large $t$. A survivor of all tests must survive each of $\lfloor 2t/m\rfloor$ independent batches even when each batch starts with the **original** family. This proves the query lemma. $\square$

## 4. The prescribed-deletion tail, also with a deletion budget

We now prove, uniformly over all $j,v,n$, for every $1<A<31/30$,

$$
 \Pr(F_j^{+v}-F_j>u)\le C_{B,q,A}(1+u)^{-A}. \tag{8}
$$

We need only large $u<Bn$, so $n$ is large. Split the arrival process into a base on $X=[n]\setminus\{v\}$ and the independent star at $v$. The base has rate $(n-2)/n$, and the star through time $Bn$ has a Poisson number of arrivals of mean $2B$ with iid uniform neighbours in $X$. Let $\mathcal U_s$ consist of all partial maps on $X$ with at most $j$ stars (deletions), proper on all base edges by time $s$ that have neither endpoint deleted. The family depends only on the base, decreases with time, and is nonempty precisely before $T_j^{+v}$.

If $\Delta:=F_j^{+v}-F_j>0$, then $F_j<Bn$, $\mathcal U_{F_j}\ne\varnothing$, and every map there sees all $q$ colours among the neighbours of $v$ observed by time $F_j$. Otherwise the missing colour would extend that map to the full graph without an extra deletion. In particular the neighbours through the **whole** horizon see $R=\{1,2,3\}$ for every such map.

Put $\ell=\lceil\log u\rceil$; the probability of more than $\ell$ star arrivals is $O(u^{-M})$ for every fixed $M$. Pad the neighbours to length $\ell$ by independent uniform draws when needed. More formally the star process uses an infinite sequence of independent uniform neighbour labels, independent of its clock, and we take the first $\ell$ labels. As in the nested-family trick of Panchenko, Lemma 6.1, condition on the entire base through $Bn$. Among the nonempty $\mathcal U_s$ for $0\le s\le Bn$ with $D_{\ell,R}(\mathcal U_s)\le z$, take the smallest one $W$ by inclusion, if any. There are only finitely many distinct families. If $\Delta>0$ and $D_{\ell,R}(\mathcal U_{F_j})\le z$, then $W$ exists, and the padded tuple must be in $A_{\ell,R}(W)$ unless the star was too long. As $W$ depends only on the base,

$$
 \Pr\big(\Delta>0,\ D_{\ell,R}(\mathcal U_{F_j})\le z\big)
   \le z+O_M(u^{-M}). \tag{9}
$$

Here take $D$ with respect to the uniform law on $X$.

For the complementary case use the full process only through the stopping time $F_j$. On $\Delta>u$ the family there must remain nonempty for another $u$ units of base arrivals. With probability $1-\exp(-\Omega(u))$ the number of these fresh arrivals is at least $t=\lfloor u/4\rfloor$. Use $z=t^{-A}$. The query lemma applies to the first $t$ fresh tests, taking $\ell\le 2\log t$ for large $u$. The lemma uses iid endpoints, whereas base pairs are distinct. Conditioning each test to have distinct endpoints costs at most $(1-1/(n-1))^{-t}=O_B(1)$ since $u<Bn$; the orientation is irrelevant. Thus, whenever the current nonempty family has $D_{\ell,R}>z$, the conditional survival probability is at most $\exp(-\Omega(u))+O_B(1)\exp(-t^c)$. This and (9) prove (8). The two conditionings are separate: the full base was fixed only in (9), not when applying the query lemma.

**Why loopless matters.** Allowing a self-loop at the removed vertex can cost order $1/n$ with a possible order-$n$ delay. In (8) the arrival process itself is loopless, not just simple after conditioning. The iid tests with replacement occur only inside the query lemma and are then conditioned to be loopless.

## 5. From a local tail to the global statements

Integrate (8) with $p<A<31/30$ to obtain the first bound of (1). Partition the random input into independent rows indexed by the smaller endpoint of each pair, including the arrival times. Write $F_j^{(v)}$ for the capped time after resampling row $v$. Deleting vertex $v$ gives the **same** $F_j^{+v}$ for both inputs and dominates each of $F_j,F_j^{(v)}$. Thus

$$
 \mathbb E|F_j-F_j^{(v)}|^p\le 2\mathbb E(F_j^{+v}-F_j)^p=O(1).
$$

Each increment of the Doob martingale revealing rows in order is the conditional expectation of $F_j-F_j^{(v)}$ given rows through $v$, so its $p$th absolute moment is bounded. For $1<p\le2$ the elementary inequality
$|x+y|^p\le |x|^p+p\,\mathrm{sgn}(x)|x|^{p-1}y+C_p|y|^p$
follows by integrating the Hölder-continuous derivative of $|x|^p$. The linear term has conditional mean zero, proving the second bound of (1) by summation.

For $1\le i\le j$, choose any size-$i$ deletion set realizing $F_i$, enlarging if necessary. For every $v$ in this set $F_{i-1}^{+v}=F_i$, since after deleting $v$ the other $i-1$ deletions can be chosen optimally. Therefore

$$
 i(F_i-F_{i-1})^p\le \sum_v (F_{i-1}^{+v}-F_{i-1})^p.
$$

Taking expectations and $p$th roots, and summing $O((n/i)^{1/p})$ over $i\le j$, proves the last bound of (1). This is the optimal-deletion telescoping step of Panchenko, §5.

### Window

Choose $B$ sufficiently large depending only on $q$. The union bound over $q^n$ colourings gives $\Pr(T_0>Bn)\le \exp(-\Omega(n))$, since every full assignment has a monochromatic fraction at least $1/(2q)$ among distinct pairs for large $n$. From (1),
$T_0=\mathbb E F_0+O_{\mathbb P}(n^{1/p})$.
Up to time $Bn$, the Poisson counting process differs from time by $O_{\mathbb P}(\sqrt n)$ uniformly, by its centred martingale and the maximal inequality. The expected number of repeated pair arrivals up to that time is $O_B(1)$, by counting colliding pairs of arrivals. The order of first occurrences is a uniform permutation of the possible edges, so the first failure in the uniform simple graph process is also
$\mathbb E F_0+O_{\mathbb P}(n^{1/p})$.
Taking $p$ arbitrarily close to $31/30$ yields the stated window. The centre here is deterministic and need not be $d_q n/2$ to the accuracy of the window.

### Energy transfer and exponential tails

A full assignment with $j$ conflicts becomes proper after deleting at most $j$ vertices, by choosing one endpoint per conflict. Hence for $0\le a<b<2B$ and $0\le j\le n$,

$$
 \Pr(V(an/2)>0)\le
 \Pr(V(bn/2)>j)+
 \frac{2 C''_{B,p,q}}{b-a}(j/n)^{1-1/p}. \tag{10}
$$

Indeed, on the event on the left but not the first event on the right, $F_j-F_0>(b-a)n/2$. Taking $j=\lfloor\epsilon n\rfloor$ before letting $\epsilon\downarrow0$ proves the transfer for $V(bn/2)=o_{\mathbb P}(n)$. Conversely, if the left side tends to one then $\liminf_n\mathbb E V(bn/2)/n>0$, by choosing a small fixed $\epsilon$ in (10).

For completeness, the minimum number of conflicts in this model concentrates about its expectation with tails $\exp(-\Omega(n))$ at any fixed linear deviation. At exactly $\lfloor bn/2\rfloor$ iid distinct-endpoint pair arrivals, changing one pair changes the optimum by at most one, so bounded differences applies. Coupling the Poisson count to this count changes the optimum by at most their absolute difference, with expectation $O(\sqrt n)$ and exponentially small linear tails. This proves the claimed concentration and shows that a subexponential lower bound on colourability probability suffices for zero normalized mean. The same argument gives exponentially small probability of fewer than $c n$ conflicts above threshold, using (10) with $d_q<a<b$.

At time $dn/2$ the underlying simple graph has distribution $G(n,1-\exp[-d/(n-1)])$. The expected number of duplicate arrivals is bounded; the probability of $\epsilon n$ duplicates is exponentially small: condition on at most $Cn$ arrivals for fixed large $C$, and dominate the duplicate indicators by iid Bernoulli variables of parameter $Cn/\binom n2$ using sequential conditional probabilities. Thus the simple and multiplicity versions of the optimum differ negligibly on the linear scale, including for exponential tails. At fixed linear deviations the same assertions transfer to $G(n,d/n)$ and $G(n,\lfloor dn/2\rfloor)$ by using a uniform edge order and the binomial count tails: the counts differ by $O_{\mathbb P}(\sqrt n)$ with exponentially small linear tails. For colourability itself, use monotonicity and fixed arbitrarily small density slack, e.g. transfer a subexponential success probability at $b$ to a strictly intermediate Poisson density $b'$ by subtracting only an exponentially small count-comparison error, prove success with high probability at $a'$ with $a<a'<b'$, then compare down to $a$. The same comparisons justify using the limiting threshold in the Poisson process. $\square$

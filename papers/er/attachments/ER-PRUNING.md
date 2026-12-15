# ER III. Removing every noncentral overlap without uniform mixing of tiny history classes

This note continues [ER II](ER-LOCAL.md). We assume only its first moment construction, not its central inequality. At the end, (8) of ER II is the sole remaining sufficient condition for the matching lower side. The trick for very small rearrangements is a self-bound on the **second moment** using an ordinary rare-graph probability. We never assert that an exponentially rare uncoloured dense-set obstruction is independently rare after planting the warnings.

Take the model, tolerances, $Q$, $Z_n$, $d,k,m,L,S$ in ER II, with $S>0$. Put $s_*=\log k+(d/2)\log(m/k)$; [ER I](ER-OPTIMIZER.md) gives
$$
 S=s_*-\frac1{2m}+O(L/m^2),\qquad c\ge1-O(L/m).
 \tag{1}
$$
A centre in a warning assignment is called hard when it is a colour, soft when it is $*$. A soft vertex has the list of missing hard colours, of size at least two. Hard vertices send their colour except on ports receiving a singleton alternative; they send $*$ on those. Soft vertices send only $*$. Across any edge with a soft endpoint a hard neighbour sends its colour. Two hard vertices on an edge have different colours: either one sends its colour, or neither does, the latter impossible since a wildcard input is not a singleton colour. The residual graph consists of soft vertices and the edges between them with intersecting lists.

## 1. Local tree bounds

Fix the large absolute integer $R=10^6$ before taking $k$ sufficiently large. Draw a directed **weak arrow** $v\to w$ if $v$ is hard, receives a hard colour from $w$, and receives that colour between one and $R$ times in all. For a hard root $v$ let $W_v$ include $v$ and all its weak predecessors along simple paths in the tree. For every soft neighbour $w$ of $W_v$, take $w$ and all residual subtrees reached from its other soft neighbours, **without** requiring list intersection on the first soft–soft step out of $w$. Let $Y_v$ count the sizes of these attachments on the tree. For a soft root put both quantities zero. Under $Q$ we have
$$
 \begin{split}
 \Pr(\text{soft})&=(1+O(L/m))/(2m),\\
 \Pr(\text{root incident to a residual edge})&=O(L/m^2),\\
 \mathbb E\big[\mathbf1_{\{v\ {\rm hard}\}}\,
       \exp\{ (L/4)(|W_v|-1)+Y_v/d^2\}\big]&\le C .
 \end{split} \tag{2}
$$
Residual components have exponential tails. Here and below $C$ may depend on the absolute choice of $R$. The first line is (11) of ER I because a root has the same degree law as a directed excess tree.

We detail the counting proof, since treating high-depth socket types as uniformly interchangeable would be invalid. Sum rooted embedded finite subtrees in the Poisson reference, exposing words at their vertices. On every internal edge the product of the two incoming letter factors divided by (1) of ER II leaves exactly the factor $q\le1$ on compatible states. The outside branches have independent scalar laws $P_d$. If an exposed vertex has $h$ internal incidences, its normalization costs at most $(1-1/k)^{-h}/Z_{\rm ext}$, by adding the internal letters one at a time. Given centre types the internal ports have at most four choices per edge; incompatible choices can be dropped. The Poisson factorial identity for $\ell$ chosen children gives $d^\ell$ times an independent $\mathrm{Po}(d)$ number of remaining children; when summing unordered groups of $\ell$ branches divide by $\ell!$ (or use ordered choices with this divisor before summing the independent alternatives). Thus the factors for all internal edges including the normalizations cost at most $C d$ per child, leaving independent exterior trials at every selected vertex.

For an exterior Poisson list put $p_i=(1-u_i)/k$ and $X_i=p_i/(1-p_i)$. By the second moment of the missing count,
$Z_{\rm ext}^{-1}\le 1+k^{-1}\prod(1-p_i)^{-1}$. Avoiding $s$ specified colours in this exterior costs, including this normalization,
$$
 \mathbb E\left[\prod_i(1-s p_i)/Z_{\rm ext}\right]
 \le e^{-ds\mathbb E p}+k^{-1} e^{-d(s-1)\mathbb E X}
 \le C^s m^{1-2s}\qquad(1\le s\le k).
 \tag{3}
$$
Indeed both $d\mathbb E p$ and $d\mathbb E X$ equal $2L+O(L/m)$. A specified hard colour costs $C/m$; the sum over hard roots costs $C$. A weak child with specified parent colour must also have at most $R$ occurrences of that parent colour externally. Choose these positions by Poisson factorial moments, paying at most $(C d/k)^j/j!$ for $0\le j\le R$ and use (3) with $s=2$ on the rest. Summing its own hard colour gives at most $C_R(1+L)^R/m^2$. The parent colour is indeed distinct. A specified soft list of size $s\ge2$ costs (3); its sum over lists costs at most $C^s m^{1-s}/s!$, and requiring intersection with a given list of size $r$ multiplies the bound by $rs/k$ by symmetry of the majorant.

Here are explicit summability checks. In a sum over rooted connected soft subtrees with each vertex given an extra factor $e^2$, a child meeting a parent list of size $r$ contributes at most $C_1 r/m^2$ **before** its incoming edge factor $C d$. This holds by induction on depth: the total descendant multiplier at a child of list size $s$ is bounded by $\exp(Cd C_1 s/m^2)\le e^s$, and the preceding list sum with $e^{2+s}$ gives the same bound for a sufficiently large fixed $C_1$. A free soft root therefore contributes $O(1/m)$, and one having an intersecting soft child contributes $O(d/m^3)=O(L/m^2)$. These estimates imply the tail statement by summing connected subtrees of arbitrary size.

For a soft attachment at $w$, expand its exponential multiplier as one plus a remainder. The factor at $w$ is $e^{1/d^2}$; at each of its soft children the residual branch of size $j$ gives $1+(e^{j/d^2}-1)$, whose second term costs at most $d^{-2}e^{2j}$. Thus selecting the remainder on the attachment, before the incoming edge factor, costs at most
$$
 \frac C m\left[(e^{1/d^2}-1)
            +e^{1/d^2}\big(\exp(Cd/(m d^2))-1\big)\right]
       =O(1/(md^2)+1/(m^2d)).
$$
The prefactor sums the soft lists at $w$; the exponential sums the selected child branches, using the preceding free soft-root bound, with the first soft–soft intersection dropped. Hence summing the attachments at a hard vertex costs a bounded factor. A chosen weak predecessor then costs at most $C_R d(1+L)^R m^{-2}m^{1/4}=o(1)$ including its edge and exponential weight. Iterating the same unordered-children bound gives a bounded total at a hard root (for example the branch sum with descendants is at most twice the one-branch bound for large $m$). Taking finite-depth truncations first proves (2), as well as finiteness of the weak trees. The probability of a nonbacktracking path of weak arrows of length $t$ **starting** at a uniform vertex is also $o_t(1)$: by reversal/counting ordered endpoint pairs its expected number equals that of corresponding paths ending at the root, bounded by the same geometric path count. Here the limit in $t$ is for fixed large $k$.

What will be used in finite graphs is the following uniform consequence. If the hard seed set has size $bn$ and the empirical local limit is $Q$, then the fraction reachable **backwards** in at most any fixed number of weak steps is at most
$$
  b+\frac{4b}L\big(\log(1/b)+O(1)\big)+o_n(1),
 \tag{4}
$$
and the fraction in soft attachments reached in a further fixed number of steps is at most $d^2 b(\log(1/b)+O(1))+o_n(1)$. Use the truncated versions of the variables in (2), Jensen on a set of mass $b$, and local convergence. For unbounded finite-radius statistics with fixed depth, uniform integrability follows from convergence of all degree moments: counts of bounded-length walks and their squares are bounded in average by fixed higher degree moments, e.g. write a walk sum using the stationary degree-biased walk and apply Hölder to the product of the visited degrees. Thus the assertions for each bounded range hold uniformly in the choice of seeds; for $b\to0$ they give vanishing fractions. To use arbitrarily long paths below we separately discard vertices starting long weak paths and vertices in large residual components, in the order $n\to\infty$, then the fixed cutoff to infinity. No empirical exponential-moment hypothesis is being assumed.

## 2. Extensions and multiplicity

Among counted assignments, the vertices in residual components that contain a cycle form an $o(n)$ set: large components have vanishing tails by §1, and a bounded cyclic component is locally visible and absent from the tree. Delete the residual edges of such components and greedily colour the remaining trees from their lists. This gives full colourings with $o(n)$ conflicts, by degree uniform integrability. In fact an assignment has at least
$$
 \exp\left\{n\left[\frac{\log 2}{2m}-O(L/m^2)-o_n(1)\right]\right\}
 \tag{5}
$$
such extensions that are balanced up to $o(n)$ separately at each fixed degree. Each isolated soft vertex has at least two choices, and (2) gives their count. To see the balance assertion, sample independent uniform list colourings on tree components (and independent list choices on discarded cyclic components). The expected degreewise frequencies tend to the symmetric ones by local convergence, first restricting to bounded components. Independence on bounded components and the small fraction in the remaining ones imply concentration, by taking the size cutoff to infinity. Use a slow diagonal for degree tolerances.

For finite balance tests, a multiplicity bound independent of the colour alphabet and the resulting pair-count inequality, see [One bit per supported set](BITS.md).

Conversely each such extension is compatible with only $\exp(o(n))$ counted assignments on its graph. Indeed suppose a vertex soft in the first assignment is hard in the second with the common extension colour. It must now receive a hard message of some other colour from its first list. The sender was soft in the first assignment since any hard neighbour there forbade its colour. Thus the edge belongs to the first residual graph. Because the sender is sending a hard colour, its other inputs suffice to supply every other colour. Repeating gives a nonbacktracking walk and hence a cyclic residual component. By symmetry any two hard-centre assignments over that extension differ only on $o(n)$ vertices, and this leaves $\exp(o(n))$ choices.

For fixed hard centres, all edges with a soft endpoint are determined. Within a hard bichromatic subgraph an oriented edge sends its colour iff some incoming edge of the opposite colour other than the reverse sends its colour. Thus the bits obey Boolean OR on the directed nonbacktracking edge graph. They are constant on each strongly connected component containing a directed cycle, and all other bits are then determined by topological order. Each cyclic component uses the directed edges of a graph cycle, by taking a shortest repeated-vertex segment of a closed nonbacktracking walk. Different components use disjoint directed edges. The number of short cycles of each fixed length is $o(n)$ by the unmarked local limit and degree moments, and the number of disjoint directed cycles longer than $g$ is at most $N/g$. Taking $g\to\infty$ gives $\exp(o(n))$ choices, as claimed.

## 3. First pruning: changes larger than $m^{-3/2}n$

Call a set $A$ of hard vertices supported if every $v\in A$ has an alternative $b(v)$ such that **all** ports receiving $b(v)$ at $v$ point into $A$. There is an absolute $\delta>0$ such that discarding assignments admitting such a set with
$$
 |A|\ge m^{-3/2}n,\qquad
 |A\cap\{\text{hard colour }a\}|\le\delta n/k\quad\text{for every }a
 \tag{6}
$$
preserves (7) of ER II. We may pay a fixed error here only because of the lower cutoff on $|A|$.

To prove this statement temporarily use a homogeneous wildcard probability $\alpha=1/(2m)$, $\theta=\vartheta_\alpha$, $p=(1-\alpha)/k$, $q_0=1-kp^2$, and independently draw stars of degree $j$ from iid $\theta$ conditioned on validity of probability $Z_j$. Ignoring high histories in the matching, the change of measure of [Warning I, (5)](../../regular/attachments/WARNING-REDUCTION.md) applies verbatim with vertex normalization $\prod_v Z_{\deg(v)}$: the iid incoming factors on a compatible pair equal $q_0$ times the reference port weight $\omega^0(x,y)=\theta_x\theta_y B(x,y)/q_0$. The conditional matching within reversed classes is uniform. On any symmetric empirical table $H$ its extra likelihood factor is at most $\exp\{(N/2)D(H\|\omega^0)+o(n)\}$ by Stirling. Before this factor the rate is
$$
 \sum_j f_j\log Z_j-\frac d2\log q_0
     =s_*-\frac1{2m}+O(L/m^2)=S+O(L/m^2),
 \qquad f_j=e^{-d}d^j/j!,
$$
by ER I (9)–(11), which have the same estimates at the indicated atom.

The actual empirical $H$ tends to $\mathbb E\omega_e$ in ER II (1), where the two scalars are independent, have mean $\alpha+O(L/m^2)$ and second moment $O(m^{-2})$ by ER I (9)–(11). Comparing the four classes hard–hard, hard–soft, soft–hard and soft–soft, the relative errors against $\omega^0$ are respectively $O(L/m^2)$, $O(L/m)$, $O(L/m)$, $O(L/m)$. For example use $1/q(u,v)=1+O(1/m)$ for classes with a wildcard, independence for the double wildcard and normalization for hard–hard. Each class is uniform by colour symmetry. Hence $(d/2)D(H\|\omega^0)=O(L^3/m^2)+o_n(1)$ by chi-square. Every admissible matching class has at least $c_1 L n/k$ sockets for some $c_1>0$.

For an upper bound on the bad count we may now average over iid $\mathrm{Po}(d)$ degrees at cost $\exp(o(n))$, because the required histogram has subexponential probability and the event is permutation-invariant. For a prescribed support vertex of colour $a$ and alternative $b$, specify its $t\ge1$ selected ports receiving $b$, and $u'$ additional, nonselected ports with prescribed input letters. If $h=t+u'$, the probability **summed over ordered distinct slots** is at most
$$
 \frac C{k m^2}(C L)^h .
 \tag{7}
$$
Indeed apply Poisson factorial moments, paying $(C d/m)^h$ and at most $(1-1/k)^{-h}$ from the normalization; the other inputs avoid $a,b$ and (3) with the constant field gives $O(m^{-3})$. The probability of specifying $j$ distinct non-self matches is at most $(C k/(Ln))^j$ by falling factorials in the bijections, even if nearly exhausted. Every selected match is non-self.

For completeness the remaining selection sum is as follows. Let $s_a$ count the vertices of colour $a$ in $A$, $\rho_a=ks_a/n$ and $A_{ab}$ those with alternative $b$. A singly selected edge from $v$ goes to a vertex of colour $b(v)$, using an additional specified input there. Its cost including both slots in (7) and its match is at most $C L\rho_{b(v)}$ summing that vertex. A doubly selected match must join $A_{ab}$ to $A_{ba}$ and costs $\lambda=C L k/n$ per specified vertex pair. If $t=1$ the vertex sends a wildcard along that selection so it cannot be double. Thus a vertex of double degree zero or one must have at least one single selection. The multiplicities $n_{vw}$ of double edges cost the divisor $\prod n_{vw}!$, and the single selections leaving each $v$ cost a divisor $u_v!$ for their number $u_v$. This follows by first ordering all incidences at the vertices, then forgetting simultaneous orders of the parallel doubles and the order of the singles. No second divisor for double edges is used.

After summing the singles we pay $\exp(C L\rho_{b(v)})$ and an extra $\min(1,C L\rho_{b(v)})$ when the double degree is at most one. Sum the doubles in each bipartite block by independent Poisson multiplicities of mean $\lambda$, paying $\exp(\lambda |A_{ab}||A_{ba}|)$. Separate the two sides by Cauchy: on one side the double degrees are independent Poisson with means at most $C L\rho_b$. The expected **square** of the extra factor is at most $(C' L\rho_b)^2$, since the probability of degree at least two is at most the square of the mean. This gives $C' L\rho_{b(v)}$ per vertex after square roots. The exponential prefactors are at most $m^{C\delta |A|}$. Sum the alternative choices via $\sum_b\rho_b=k|A|/n$, then sum centres and sets. The bound at $s=|A|$ relative to the homogeneous prefactor is
$$
 \binom ns k^s
 \left[\frac C{k m^2}m^{C\delta}L\,\frac{ks}{n}\right]^s
       \le [C' L m^{-1+C\delta}]^s.
 \tag{8}
$$
Choose $\delta$ sufficiently small. The exponential saving for $s\ge m^{-3/2}n$ dominates the entire $O(L^3/m^2)n$ error above for large $m$. This proves the discard assertion. Write $Z'_n$ for the remaining count; $\mathbb E Z'_n=\exp(nS+o(n))$.

## 4. Tiny changes: a bootstrap against an uncoloured dense set

Call a pair near if, after a colour permutation, at most $\delta n/k$ hard vertices of the first in each colour change colour or become soft in the second. Write $A$ for all these vertices. Every $v\in A$ has an alternative $b(v)$ absent among unchanged hard neighbours: take its new colour if hard, or any other colour than its old one in its second list if soft. An input of this colour in the first assignment comes from a hard neighbour of that colour. Thus $A$ is supported, and $x=|A|/n<m^{-3/2}$ by §3.

For each $v\in A$ choose one such witness. Let $B_0$ be the vertices with more than $R$ inputs of their witness colour; put $b=|B_0|/n$. There are two deterministic constraints.

1. One may follow chosen supports from $A\setminus B_0$, along weak arrows, to $B_0$ or for arbitrarily many nonbacktracking steps. Indeed when arriving at a vertex, that vertex sent a hard letter to the preceding one; excluding the back socket it still receives all alternatives. Also each vertex with just one selected support cannot form a double selection. Counting selected incidences therefore gives
$$
 e(A)\ge |A|+r |B_0|,\qquad r=(R-1)/2 ,
 \tag{9}
$$
where $e(A)$ counts internal edge occurrences: witness size one pays one full edge, size at least two pays at least half the size.
2. Let $P$ be the vertices soft in the first and hard in the second. Except in cyclic residual components of the first, each belongs to an attachment of $A$ as in §1. Indeed away from neighbours of $A$ the new colour must belong to the first list (otherwise forbidden by an unchanged hard neighbour). Another colour of that list must now be received from a hard sender. That sender was soft originally, since the vertex is not adjacent to $A$. If the sender is adjacent to $A$, we reach an attachment, allowing the last soft–soft edge not to be residual. Otherwise the sender's new colour is in both first lists, giving a residual edge. Continue without retracing using the fact that the sender's other inputs suffice. This proves the assertion. Also $|P|\le |A|+o(n)$ by the single hard counts.

Pass to any subsequence with limiting $b,x$. By (4) and the first deterministic constraint, the possible vertices in $A$ for given $B_0$ are covered, up to a vanishing fraction, by its weak predecessors. More explicitly use paths of length at most $t$ and also include **all** vertices of the first assignment starting a nonbacktracking weak path of length $t$. The second set has vanishing limiting fraction as $t\to\infty$ by §1. For $P$ use in addition the attachments of these sets, discarding all vertices in large residual components. The vertices within two steps of the exceptional set have vanishing fraction by degree moment bounds, and the residual components meeting those neighbours likewise have vanishing total fraction, by cutting off component sizes first. These deterministic supersets depend only on the first assignment and $B_0$, not on the witnesses. Thus when $b=0$ in the limit, $x=0$ and the number of possible second assignments per first has zero log rate by §2. If $b>0$ in the limit, put $J=\log(1/b)$. Since $J\ge1.5L$, the limiting bounds for $A$ and $P$ candidate fractions are at most
$$
 20 bJ/L,\qquad 4 d^2 b J
 \tag{10}
$$
respectively; we use slack to absorb fixed constants in (4) at sufficiently large $m$.

In this latter case the log number per vertex of possible second assignments at the specified seed size is at most $500 bJ$ in the limit. Indeed choosing $B_0$ costs at most $b(1+J)$; each position of the first superset can be unchanged or receive a new label, costing at most $(20 bJ/L)\log(k+2)$. For the promotions to hard use at most $20 bJ/L$ mass among at most $4d^2 bJ$ possibilities with $k$ choices each. The binomial bound gives at most
$(20 bJ/L)\log(e k\cdot 4d^2 L/20)$
for large $m$ (enlarging the abstract candidate set beyond $n$ is harmless). Finally the permutation and the remaining warning bits cost $o(n)$ logarithm by §2. The same zero-rate conclusion for $b\to0$ follows by first limiting the candidate fractions, then using continuity of binary entropy.

Yet (9) has probability at most $\exp[-2000 bJ n+o(n)]$ for positive limiting $b$. Indeed ignore the degree histogram at subexponential cost by ER II (7), and test all sets of fraction $x$ against the original $N/2$ independent vertex pairs. For each set a pair lies inside with probability $x^2$. The binomial expectation bound and the union bound give log rate at most
$$
 x\log(e/x)+(x+rb)\log\frac{e d x^2}{2(x+rb)}
       \le x\log(Cd)-rb\log(1/(C d x)).
$$
By (10) the first term is at most $40 bJ$ for large $m$. Moreover $\log(1/(Cdx))\ge J/5$: using (10) the subtracted log from $J$ is at most $\log m+\log J+O(1)$, uniformly for $J\ge1.5L$. This gives the asserted saving with room. Permuting the assigned degrees does not affect this graph event.

Let $M=\mathbb E[(Z'_n)^2]$. We claim that the entire near contribution is at most
$$
 e^{o(n)}\sqrt M . \tag{11}
$$
Group by $|B_0|,|A|$ and use deterministic bounds for the number of second assignments per first. In each group the expected number of possible first assignments is at most $\mathbb E[Z'_n\mathbf1_{\{(9)\ {\rm possible}\}}]\le\sqrt{M\,\Pr((9)\ {\rm possible})}$ by Cauchy. For positive limiting $b$, half the graph saving more than covers the multiplicity; for limiting $b=0$ use probability at most one. A maximizing subsequence among polynomially many sizes proves (11). This is why no uniform finite-size expansion inside a vanishingly small history class is needed.

## 5. Mixed overlaps and conclusion

The mixed region consists of pairs not near and with hard-centre overlap larger than $\eta/m$ in some cell, for fixed $\eta>0$. We show that their expected number is at most $\exp(n[2S-\Omega(1/m)])$. We include details on the degree averaging because vertex and socket overlaps are different.

Use extensions from §2. At degree $j$ let $X^j$ be the limiting overlap of a pair of extensions, normalized to be doubly stochastic. Put $X=\sum_j f_j(j/d)X^j$, the **socket** overlap. Its entries differ from the vertex overlap $\sum_j f_j X^j$ by at most $\mathbb E|D/d-1|\le d^{-1/2}$. Thus every extension pair has a cell of $X$ exceeding $\eta/2$ for large $m$. Also $X$ cannot have an entry $\ge1-\delta/4$ in every row. Such entries would form a permutation, with at most $(\delta/4+d^{-1/2}+o_n(1))n/k$ extension discrepancies in each first colour. Hard vertices of the first becoming soft while retaining the extension colour number at most $[(1+O(L/m))/(2m)+o_n(1)]n/k$ per colour by balance and the second hard-centre counts. This would be a near pair.

For ordinary degree-balanced colouring pairs with $o(n)$ conflicts the excess rate above $2s_*$ is at most the mean over rows $x$ of $X$, with corresponding $x^j$, of
$$
 -\sum_j f_j D(x^j\|U_k)+\frac d2\sum_i x_i
                 \log\frac{k(m-1+x_i)}{m^2} .
 \tag{12}
$$
The same holds over columns. Indeed count the overlaps by degree using vertex multinomials. For the pairing let $r_a=X_a/k$ and let $H$ be the symmetric oriented endpoint table, both margins $r$. Its exponent is $-(d/2)D(H\|r\otimes r)$ by pairing factorials. In the limit it is supported on pairs differing in both coordinates. Projecting $r$ onto each allowed row therefore costs at least $-\sum_a r_a\log[(k-2+X_a)/k]$ in this divergence. This gives (12). Vanishing conflict and balance tolerances are harmless by compactness at fixed $k$ and the convergent degree tails.

Here are the line estimates used in (12). Relative to
$G_0(x)=-D(x\|U_k)+(d/2)\sum_i x_i\log[k(m-1+x_i)/m^2]$,
the additional upper allowance is at most
$$
 \sum_i e^h g_d(x_i e^{-h}),\qquad
 g_d(z)=\exp[d(z^{1/d}-1)]-z,
 \tag{13}
$$
for every $h$. This is [South, ER Additive Constant, §4](ER-ADDITIVE-CONSTANT.md) with zero extra price. Test entropy at degree $j$ by $(j/d)\log x_i$, centre the log-sum by $(j/d-1)h$, use $\log v\le v-1$ and the Poisson generating function. At $j=0$ the test is zero also at $x_i=0$, as accounted for by $g_d(0)=e^{-d}$. For $\max x_i\le1/3$ take $h=-\log k$ to get $O(D(x\|U_k)/k)$; for maximum $1-u\ge1/3$ take $h=0$ to get $O(uL/m+L/m^2)$. For instance $g_d(z)\le C(1+\log_+ z)(z\log z-z+1)/d$ on $[0,k]$ by Taylor on $z\ge1$ and by putting $z=e^{-v}$ on $z<1$, using $g_d\le e^{-v/2}v^2/(2d)$ for $0\le v\le d$ and $e^{-d/2}$ above. In the second case the maximum contributes $O(u^2/d)$; among the others $z\ge m^{-4}$ contributes $O(z L^2/d)$ and smaller coordinates cost $O(m^{-4})$ each.

Apply the elementary $G_0$ estimates of [Warning I, §6](../../regular/attachments/WARNING-REDUCTION.md) with these errors. They give the following upper bounds on (12)'s individual line:
* for maximum $\le1/3$, both $-.9 L\|x-U_k\|^2$ and $-.44 k\sum_i(1/k-x_i)_+^2$;
* when the maximum stays in a compact subinterval of $(0,1)$, $-c_2 L$ with $c_2>0$ depending on that interval;
* for maximum $1-u\ge1/3$, writing $w$ for the normalized remainder,
$$
 .52/m-c_3 uD(w\|U_m)-.95u\,\mathbf1_{\{mu>16\}},\qquad c_3>0.
$$
Indeed the small-line proof uses the decreasing scalar divergence per squared deviation with values $3\log k+O(1)$ at $1/3$ and $k/2$ at $1/k$, versus a positive term at most $dk/(2m^2)$ times squared deviation. For the large line the equalized-remainder upper bound there is $-s_*+u[1-\log(mu)+(1+1/m)uL]$ with a negative remainder price $-c_3uD(w\|U_m)$. It still applies because $d/(2m)\ge L$ and (1) gives $s_*\ge1/(2m)-O(L/m^2)$. The error in (13) is negligible at $mu\le16$ and absorbed by the slack above it.

For a [short proof using a fixed entropy test](../../shared/overlap.md), one can reduce the fixed cutoffs and obtain $.4/k$ directly from rows. We retain the original two-orientation calculation below.

Consequently (12) is at most $-.38/k$ in the mixed region. Indeed a maximum in a fixed compact subinterval already suffices as all other lines together contribute at most $.52 k/m$. Otherwise split both orientations into small lines with maximum below $\min(\eta/2,1/3)$ and large lines with maximum above $1-\delta_1$ for a fixed $\delta_1<\min(\delta/4,\eta/2,1/3)$. The large maxima form a partial permutation of size $h$ with $1\le h<k$. If both orientation sums exceeded $-.38$, apply the small-line deficit bound at the intersections with the opposite large lines, using $(1/k-z)_+^2\ge1/k^2-2z/k$. Summing both orientations gives
$$
 -.76<2(.52+.88\cdot16)h/m-.88h(k-h)/k ,
$$
where the term $.88u$ for $mu>16$ was paid by $.95u$. This forces $k-h=O(1)$: for $h\le k/2$ it first forces $h=O(1)$ and then fails even for $h=1$. The initial line bounds also give $\sum_{\rm large} u(1+D(w\|U_m))=O(1)$. Thus the total mass from large rows to the bounded set of small columns is $o(1)$ by testing the divergence by $L/2$ times the indicator of that set. A remaining small column must place nearly unit mass in boundedly many small rows, contradicting the small-line squared-distance bound. This proves the gap.

By (5) and the subexponential multiplicity in §2, the mixed rate is at most
$$
 2s_*-.38/k-(\log2)/m+O(L/m^2)
     \le 2S-\Omega(1/m)
 \tag{14}
$$
since $1-\log2<.38$.

**Conditional conclusion.** If (8) of ER II holds for this $k,d$, then by (11), (14) and ER II §3,
$$
 M\le \exp(2nS+o(n))+\exp(o(n))\sqrt M .
$$
As $S>0$ this yields $M\le\exp(2nS+o(n))$. Cauchy and §3 give $\Pr(Z'_n>0)\ge\exp(-o(n))$. Every counted assignment has an extension with $o(n)$ conflicts. By the histogram cost in ER II, this event has subexponential probability in the independent-endpoint model. Bounded differences then yields $o_{\mathbb P}(n)$ optimum conflicts in that model. A bounded expected number of loops, and $o_{\mathbb P}(n)$ extra or removed pairs to couple the edge counts, make no density difference. [South, Window Transfer, §5](WINDOW-TRANSFER.md) gives colourability whp at any strictly smaller density.

In particular, proving **only the central conditional information inequality** for all such parameters with $S>0$ would identify the true threshold with the unique zero from ER I. The present pruning and the first exponent do not assert that inequality.

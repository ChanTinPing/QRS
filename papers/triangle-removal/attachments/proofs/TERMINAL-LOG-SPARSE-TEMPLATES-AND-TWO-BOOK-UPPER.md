# JSP-000960 — two-book upper bound, including overlap and exchanged roles

## 1. Statement

Write $p_*=(2n)^{-1/2}$. Fix constants $C_0<\infty$ and $a<\infty$. Let $F$ be any prescribed labelled, triangle-free simple graph with at most $C_0\log n$ nonisolated labels and edges and such that
$$
   |E(F[U])|\le a|U|\qquad\text{for every subset of its labels }U.      \tag{1}
$$
There is one genuine good-prefix event $\mathcal G$, independent of $F$, of probability $1-o(1)$, such that uniformly,
$$
    \mathbb P(\mathcal G,\ F\subseteq G_*)\le (1+o(1))p_*^{|E(F)|}.    \tag{2}
$$
A prescribed $F$ containing a triangle has left side exactly zero. Isolated seed labels can be removed, as they do not affect the event.

For two logarithmic books take the union of their **distinct** positive spokes. On any subset $U$ each book has at most $2|U|$ edges, so (1) holds for the union with $a=4$. This gives relative $1+o(1)$ both for two vertex-disjoint books and for every overlap, including equal books, equal roots, roots acting as tips in the other book, and two originally disjoint pairs of roots with crossed tips. The exponent is the actual number $4k-|E(F_1)\cap E(F_2)|$ for two $k$-tip books. In particular this supplies all upper bounds in the [audited second-moment interface](TERMINAL-MAX-CODEGREE-TWO-BOOK-SECOND-MOMENT.md); a true one-book relative lower on the same prefix event remains separate.

The event $\mathcal G$ is the deterministic-clock-ensemble tracking and spread event used in the one-book argument and the original linear-contact ledger. Choose the thin cut exponent sufficiently small for the fixed $a$ in (1); no new random event depending on the union or its embedding is imposed. For combining with a lower bound the cut and this event must be chosen in common.

## 2. Disable all planted wedge closures, rather than just the named pages

At the true accepted-step handoff $H$, put $p=n^{-1/2+\epsilon+o(1)}$, $h=np^2$, $Q(t)=(1+2ht)^{-1/2}$, $q_0=Q(1)$. The high-probability actual prefix is unchanged. Conditional on $H$, use its usual independent uniform priorities, the same in both continuations. In the comparison list omit
$$
   \mathcal D(F,H)=\{T\in \mathcal T(H): |E(T)\cap E(F)|\ge2\}.
                                                                    \tag{3}
$$
This is a deterministic list given $F,H$, not a condition on the random clocks. The number of disabled types is at most $\sum_x\binom{d_F(x)}2\le 2|E(F)|^2=O(\log^2n)$. On the real event $F\subseteq G_*$, no member of (3) is accepted. Removing altogether any collection of unaccepted types leaves the accepted trajectory unchanged, by induction in the priority order. Thus the real positive event is included pathwise in the modified positive event. No monotonicity is asserted off real success. In particular a mixed face with two planted spokes from different books is omitted even when it was not an original page of either book.

## 3. Regular private estimates are uniform over (3)

The disabled comparison is only a perturbation of the triangle list, not of the prefix edge set or its spread law. For each resource it deletes at most $d_0=O(\log^2n)$ incident types; the normalized linear operator $C$ in the private equation has perturbation with maximum row norm at most $2d_0/h$. The unmodified bound is
$\sup_{s\le S}\|e^{-sC}\|_{\infty\to\infty}\le P$
for $S=\frac12\log(1+2h)$, $P=\operatorname{polylog}(n)$, on the common prefix event. Duhamel bounds the modified semigroup by $P\exp(2PSd_0/h)=O(P)$. The normalized initial forcing changes by at most $d_0/h$. The same incidence contraction as in §2 of the one-book proof applies with these two changes: the incidence sums retain bounded normalized row norm and the removed incidences are absent from both the root and directed equations. It gives $Q(t)(1+O(n^{-c}))$ for the private survival profiles uniformly through $t\le1$, including profiles with the parent omitted, and maximum private candidate hit $O(\log n/h)$, for a fixed $c>0$. The paired-scanner time envelope $C Q(t)^2$ and the cost of omitting a polylogarithmic number of further core candidates are therefore unchanged. The absolute cap $O(h)$ on entries in any candidate list remains valid directly from the old prefix, regardless of (3).

## 4. Complete ledger checks for overlapping seeds

Enroll all the resource seeds $E(F)$ at once, assigning one root/color to each **distinct** edge, even if it appeared in both books. A geometric initial label has one enrollment and may be shared by many root resources without joining their ordinary incidence trees. An ordinary birth creates a new label with its two older neighbors and joins its two child resources to its unique pivot. Extra host edges are still registered, whether or not they belong to a disabled triangle; disabled types never enter an enabled scanner list.

1. An enabled exceptional face must use an extra. Indeed a fully ordinary face on initial labels would be a planted triangle. If its latest label is noninitial and its other two adjacencies are ordinary, they are exactly the two backwards ordinary edges from that vertex's birth. Consequently the face was its ordinary birth type.
2. For a face with only one extra $g=xy$, if the three labels were initial, its other two edges are in $F$, and (3) has omitted it. Otherwise, if the other label $z$ is newer than both endpoints, its two older ordinary edges are $zx,zy$; it was born on pivot $g$, possibly itself an extra resource, and the face is ordinary. In all remaining cases the later endpoint of $g$ is noninitial and $z$ is one of its two earlier ordinary neighbors. This gives at most two enabled exceptional faces per $g$, independent of any planted codegree. These cases exhaust the total enrollment order once initial labels are treated together.
3. If $j$ extra edges are enrolled, any ordinary edge in a face with at least two extra edges has both endpoints in the set $W$ of their at most $2j$ endpoints. By (1), the old seed edges among $W$ number at most $a |W\cap V(F)|$. Later labels among $W$ contribute at most two backward ordinary edges each. Thus there are $O_a(j)$ such ordinary resources over all those faces. An all-extra face contributes zero ordinary resources. The number of eligible exceptional faces may be quadratic but the ordinary contacts are linear.

The fixed-degree restriction of the earlier growing forest proof was used in precisely the initial case of item 2 and the sparsity input of item 3. The replacement above preserves both bounds. Mark the $O_a(j)$ contacted ordinary resources and the first birth loci of noninitial extra endpoints; initial endpoints, including all common hubs, need no witness. The union of selected ancestry inside any ordinary tree has its segment ends among these marks and the touched seeds. Hence it splits into $O_a(j)$ chains and touches at most $C_a j$ seed **resource** trees. Additional ordinary side-connection cuts still merge distinct parts of a forest, and need only $O_a(j)$ further cuts. Eager listings cause no extra case: a repeated type on two distinct focuses has all its labels enrolled; if it is not their ordinary connecting type, it is one of the eligible exceptional faces just included. An omitted face is never read.

For each conforming true transcript, retain one raw-time direction per physical ordered chain, and the completed outside preceding failures from the paired scanners. The ordinary-incidence forest and the fact that all eligible exceptional contacts were included give no shared off-core types between the retained completed checks or unaffected roots. As in the first-read calculation of 4f6eb08, make distinct outside reads independent private occurrences and drop the no-repeat restriction for an upper bound. This supplies the independent product of the necessary $CQ(s)^2$ factors at the selected chain times and $[q_0(1+O(n^{-c}))]^{(r-C_a j)_+}$ from the untouched full root queries, where $r=|E(F)|$. The $O_a(j^2+j)$ core omissions at a focus use the private hit estimate of §3; no successful clock has been conditioned on a completed true transcript. In particular the same polymer counting here depends on the number of extra edges, not on the number of initial geometric vertices shared by two books.

## 5. Uniform stopped bound

For clarity, the timed skeleton count after the geometric substitution is as follows. With $m$ ordinary births, $j\ge1$ extras and $O_a(j)$ ordered chains, count shapes by $C^m(r+m+j)^{C_a j}$ (initial seed choices and all marked contact/birth positions are endpoint references), and sum over embeddings using the stopped prefix spread for the $r+j+2m$ specified edges. After summing the labels this is $p^{r+j}h^{m+O_a(j)}$, up to the usual per-edge spread factor absorbed in the shape and polylogarithmic terms. The ordered time simplex has weight at most
$$
   h^{C_a j}(C(j+1)a_h)^m/m!,\qquad
          a_h=\int_0^1 Q(s)^2\,ds=O(\log h/h).
$$
The $O_a(j)$ cut losses were included in the front power of $h$. Summing $m$ proves the same completed contribution bound
$$
   p^{r+j}h^{C_a j}(\log n)^{C_a j}
      [q_0(1+O(n^{-c}))]^{(r-C_a j)_+}.                         \tag{4}
$$
The first-$(r+1)$-extra stopped branch has the analogous bound without root charges, retaining the old convention of stopping before evaluating an overshooting birth. Choose real raw depth $D=\lceil n^\theta\rceil$ with $0<\theta<1/2$, $\epsilon\ll\theta$. A raw path of depth at least $D$ has conditional probability, summed over roots, at most $r(Ch)^D/D!=o(q_0^r)$ on the prefix event. All counted cut supports have size $O(rD+r)$, within the stopped spread domain. The raw cutoff is an error event for the genuine comparisons, not a fabricated negative answer.

At zero extras one retains the full product of all $r$ private survival profiles by the same first-read upper argument, and uses sharp stopped prefix spread $p^r(1+o(1))$ for the bare $O(\log n)$ positive edges. Normalize all positive-extra branches by $p^r q_0^r$; the cost of missing root charges is at most $h^{C_a j}$, including the capped branch. Take $\epsilon>0$ fixed sufficiently small that $p h^{C_a}(\log n)^{C_a}\to0$ with the enlarged exponent. Then the total relative positive-extra loss is $o(1)$. Finally $pq_0=p_*(1+O(1/h))$ and $r=O(\log n)$. This proves (2) with one common event and finishes the two-book upper. No step uses a lower comparison for disabled pages or an unconditioned rare-event estimate for failure of $\mathcal G$.

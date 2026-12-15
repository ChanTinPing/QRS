# JSP-000960 — Terminal masks need only the triangles they can see

**Deterministic-mask projection theorem, with a quantified static bound.** This is about terminal edge bits, not the times at which edges are deleted. Let $G_*$ be the random greedy triangle-removal terminal graph, $D=2|E(G_*)|/n$, and $p_G=D/(n-1)$. In a uniform ordered $r$-sample, query a deterministic set $J\subseteq\binom{[r]}2$ of pairs. Write $t(J)$ for the number of triples all of whose pairs are in $J$. In each of the following whole-block ranges,
- $r\asymp\sqrt n$, $rD/n\to\lambda\in(0,1)$: the full subcritical block theorem, audited in #25;
- $\delta=1-rD/n\to0$, with $\delta\ge r^{-1/4+\varepsilon}$ in probability for some fixed $\varepsilon>0$: the moving-window block theorem, audited in #25,

the following hold uniformly in $J$, in probability over $G_*$:
$$
\begin{split}
d_{\rm TV}\bigl(\mathcal L((H_e)_{e\in J}\mid G_*),
  \mathcal L((X_e)_{e\in J}\mid\text{no triangle of }J)\bigr)&=o_{\mathbb P}(1),\\
d_{\rm TV}\bigl(\mathcal L((H_e)_{e\in J}\mid G_*),
  \mathcal L((X_e)_{e\in J})\bigr)&=1-\exp(-p_G^3t(J))+o_{\mathbb P}(1).
\end{split} \tag{1}
$$
Here $H$ is the true induced block and the $X_e$ are independent ${\rm Ber}(p_G)$ before the displayed conditioning. The error bound in the proof is independent of $J$; an adaptive selection of mask from already revealed bits is not asserted. The theorem is conditional on the true unlabelled/labelled host in exactly the same ordered-injection sense as the full-block input.

In particular, at this terminal scale a deterministic bipartite mask is simply independent bits, even when two visible edges form a wedge that could have closed on an unqueried pair. The early-time exact-time obstruction on a balanced bipartite mask is specifically about *simultaneous deletions on a common hidden closure*, not about these terminal bits. At this scale the first obstruction to uncoupled terminal bits has a simpler description: a nonvanishing mass of **fully queried triangles**. For a complete mask $p_G^3t(J)\to\lambda^3/6$; the complementary event gives genuine TV loss. For any deterministic $J$ (also outside the proved whole-block ranges), the same fully visible triangle event always supplies a lower bound, because the true terminal graph never contains a triangle. The upper bounds in (1) are not claimed in the true critical window.

## 1. Static erasure lemma

Fix $r,p,J$ and let $P$ be product edges at probability $p$ on all pairs of $[r]$. Write $X$ for the visible edges, $A$ for absence of a triangle with three queried pairs, and $B$ for absence of every geometric triangle with at least one unqueried pair. The pushforward of $P(\cdot\mid A\cap B)$ to $J$ has density
$$
 L(X)=\frac{\mathbb P(B\mid X)}{\mathbb E[\mathbb P(B\mid X)\mid A]}
$$
against the visible reference $P_X(\cdot\mid A)$. Using two independent copies of the hidden bits behind the same $X$, with hidden no-triangle events $B_1,B_2$, gives the exact identity
$$
 1+\chi^2=
 \frac{P(A)P(A\cap B_1\cap B_2)}{P(A\cap B)^2}. \tag{2}
$$
No independence of mixed triangles given the visible bits is assumed.

For $p^3\le 1/2$ let
$$
 \epsilon(r,p)=r^3p^6+r^4p^5+r^3p^4.
$$
Uniformly in $J$,
$$
 \chi^2\le e^{C\epsilon(r,p)}-1,\qquad
 \log P(A)=-p^3t(J)+O(r^3p^6+r^4p^5). \tag{3}
$$
For a self-contained no-event estimate, let $E_i$ be events requiring designated sets of independent bits to be 1, with dependency meaning shared bits, all of probability $p^3$. Given the absence of all earlier events, the conditional probability of $E_i$ is at most $p^3$ by Harris. For the reverse bound, first condition only on absence of the earlier events whose supports are disjoint from $E_i$. Call this event $R$; it is independent of $E_i$. When imposing absence of the remaining earlier events, the denominator is at most one and the numerator is at least
$$
 p^3-\sum_{j<i,\,j\sim i}P(E_iE_j\mid R)
       \ \ge\ p^3-\sum_{j<i,\,j\sim i}P(E_iE_j),
$$
where the last step is again Harris (the product event is increasing and $R$ is decreasing). Consequently for any of the three denominators/numerators in (2) the log no-event probability equals $-p^3$ times the number of its indexed triangles, with absolute error at most
$$
 C\left(\#\{i\}\,p^6+\sum_{j<i,\,j\sim i}P(E_iE_j)\right).
$$
In the two-copy family, distinct geometric triangles can share at most one bit and there are $O(r^4)$ overlapping pairs, whose joint probability is $p^5$. The same geometric triangle has two indexed events only if it is mixed, so it shares at most two bits across copies and contributes at most $p^4$, with $O(r^3)$ such pairs. The wholly visible events are each included once. These are all shared-bit pairs; sharing only a vertex does not count. For $A$ alone the second type is absent. The leading exponents in (2) are proportional to $t(J)+(2\binom r3-t(J))-2\binom r3=0$. This proves (3). In the whole-block ranges of (1), $rp_G=O_{\mathbb P}(1)$, so $P(A)$ has a uniform positive lower bound on the usual good hosts and (3) gives a uniform $O(r^{-1/2})$ static TV error. The multiplicative argument is stronger: the bound (3) does not pay $1/P(A)$ as a separate loss when $P(A)$ is small.

The full actual block to full static triangle-free block is separately $o_{\mathbb P}(1)$ by the cited inputs. Push it through the projection to $J$ and use (3). Finally $d_{\rm TV}(P_X,P_X(\cdot\mid A))=1-P(A)$, which proves (1) by the triangle inequality. The lower bound $1-P(A)$ in arbitrary actual masks needs only support on $A$ and not the block comparison.

## 2. What this says beyond fixed $rp$

Purely for the **direct static** law on $[r]$, (3) also permits growing $rp$. For $p\asymp n^{-1/2}$, all deterministic masks can erase hidden edges with this unaltered activity whenever $r=o(n^{5/8})$. This is a sufficient range from the relative second moment, not a theorem about the full actual terminal block there. At larger $r$ shared-one-visible-edge pairs in the replica estimate can have order-one total weight. One must then check at least an observable density change before interpreting this as a need for a new dependence parameter. No assertion that $5/8$ is the sharp correlation boundary follows from (3).

In particular one should distinguish three questions: (i) whether visible triangles can be ignored (usually no once $p^3t(J)$ is order one); (ii) whether invisible closures materially modify the *visible activity*; and (iii) whether they induce genuine visible dependence beyond change of activity. In the proved actual subcritical terminal ranges the answers to (ii) and (iii) are both no, uniformly over deterministic masks. At fixed early observation windows, the visible simultaneous-time pattern instead detects (iii) directly on a mask with no visible triangles.

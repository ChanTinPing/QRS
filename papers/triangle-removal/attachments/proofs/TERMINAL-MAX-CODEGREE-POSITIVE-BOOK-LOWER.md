# A positive-survival lower bound for one growing book

**Proof candidate for independent audit.** Let $G_*$ be the genuine terminal triangle-removal graph. For $k=O(\log n/\log\log n)$, this note gives a relative lower bound for a single prescribed $K_{2,k}$, and the corresponding lower conditional first moment on typical handoffs. It does not give the relative upper bound for two disjoint surviving books. That is a separate hypothesis of [the two-book second-moment criterion](TERMINAL-MAX-CODEGREE-TWO-BOOK-SECOND-MOMENT.md).

## 1. The fixed polynomial cut and its book count

At the accepted-step handoff $H$, write $p\sim n^{-1/2+\theta}$, $D=np^2$, and $q=(1+2D)^{-1/2}$, taking $\theta>0$ sufficiently small and fixed. On the common label-invariant good event $\mathcal G$ for the handoff, with probability $1-o(1)$, use:
- $\operatorname{codeg}_H(x,y)=D(1+O(n^{-c}))$ uniformly;
- $q_e(1)=(1+O(n^{-c'}))q$ uniformly for the independent-occurrence single-edge assays; each first-level candidate's success probability $I_{e,T}(1)$ is $O(\log D/D)$, and the off-path two-focus estimates of the independent recursion hold;
- the stopped small-support spread $\Pr(J\subset H,\mathcal G)\le (p\exp(o(1)))^{e(J)}$ uniformly for deterministic positive patterns $J$ on $O(\log^2 n)$ labels.

These are the fixed polynomial inputs of the growing-star quotient, §1 and Appendix and the stopped geometry lemma, §§1–4. We may intersect $\mathcal G$ with any further label-invariant event from the **past of the same handoff** of probability $1-o(1)$; all positive spread upper bounds persist and the lower book count is pointwise on that event. The continuation clocks are fresh conditional on the full handoff past, so conditioning on such an event does not change their conditional law. The numerical exponents $c,c'>0$ are fixed after choosing $\theta$. The path-count constant below is absolute for the one- and two-tip seeds. Choose $\theta$ after that constant and before $n\to\infty$.

A prefix book is an anchor pair $A$ and a $k$-set $S$ of its common neighbors in $H$. On $\mathcal G$, their total is uniformly
$$
        |\mathcal B(H)|=(1+o(1))\,\mathcal N_H,\qquad
        \mathcal N_H=\binom n2\,D^k/k!.                       \tag{1}
$$
This uses the uniform codegree error and $k^2/D=o(1)$. Let $\mathcal B^\circ(H)$ retain books with no additional edge among the $k+2$ book labels. The expected discarded count on $\mathcal G$ is $O(k^2p)\mathcal N_H=o(\mathcal N_H)$. For an anchor chord, choose it and one marked tip: the three-edge triangle costs $O(n^3p^3)$ by prefix spread, and complete $k-1$ more tips from that anchor pair, at most $(1+o(1))D^{k-1}/(k-1)!$ ways. For a tip chord choose the two marked tips plus the anchors: the five-edge pattern costs $O(n^4p^5)$, and complete $k-2$ tips. Both are upper counts over unordered books with only harmless constant factors from orientations. A missing handoff is outside $\mathcal G$ and does not contribute to the lower bound.

## 2. Conditioning on success of *all* roots

Given $H$ and one fixed prefix book, run an independent-occurrence assay for each of its $2k$ root edges, with distinct occurrence arrays even where labels are shared. In this section a positive root means its edge survives in that ideal test. Denote by $\mathcal A$ the event that all its root answers are positive. Then
$$
    \Pr_{\rm ind}(\mathcal A\mid H)
          =\prod_{e\in E(A,S)}q_e(1)=(1+o(1))q^{2k}          \tag{2}
$$
uniformly on $\mathcal G$.

The conditioning in the next argument does **not** divide by the right side of (2). For each root $e$, its first-level candidate blocks consist of the candidate's uniform clock and the independent occurrence subtree at that candidate. These blocks are independent conditional on $H$, across candidates of that root and across roots. The root is positive exactly if every first-level block fails to delete it. Hypothetically evaluate each block at its own clock regardless of earlier siblings at the root; this evaluates exactly the branches used on the positive event. Thus under $\mathcal A$ these hypothetical blocks are still independent, each restricted only to its own failure event of probability $1-I_{e,T}(1)$.

In particular a specified path or two specified paths that use at most two first-level blocks, and whose descendant visitation requirements are evaluated inside those chosen blocks, have probability under $\mathcal A$ at most
$$
          \prod_{\text{used }(e,T)}
                      (1-I_{e,T}(1))^{-1}
                    \le 1+O(\log D/D)                       \tag{3}
$$
times their unconditional hypothetical-block probability. This is an upper bound on necessary path events. It need not condition on a path being reached or on a particular successful/failed child result later visited. It gives no analogous inequality when conditioning on positivity of *the genuine shared-array* roots.

The genuine book assay reads each real triangle clock with a single shared priority. Couple it with the independent-occurrence arrays by assigning a real type its priority at its first occurrence read and stopping the comparison before any repeat of that type at a genuinely new occurrence coordinate. Deferred decisions give the true priority law until the stop; draw all other real types independently and complete the genuine assay on the resulting real array. On no repeat, the outcomes agree, including when candidate lists are read eagerly. Thus if $\mathcal C$ denotes a repeated real type among the ideal book's complete read sets, then
$$
 \Pr(E(A,S)\subset G_*\mid H)
     \ \ge\ \Pr_{\rm ind}(\mathcal A\mid H)
               [1-\Pr_{\rm ind}(\mathcal C\mid\mathcal A,H)] .
                                                               \tag{4}
$$
This coupling can be made separately for each book, since we use (4) only to bound its conditional expectation.

## 3. A tilted one-/two-root defect estimate

A repeat involves one or two of the book's root arrays. For that one-/two-root sublist, retain its roots and the full two-edge support from the anchor pair to each tip of those roots. Its seed is a one-tip path or a two-tip $K_{2,2}$, with $m\in\{1,2\}$ tips, $v=m+2$ labels and $r_0=2m$ seed edges. There are only finitely many choices of distinct queried root edges inside one seed. All seed labels are enrolled initially, and allow every other adjacency between them as an initial defect. An ordinary birth introduces a fresh third label of a visited triangle and its two edges to the pivot endpoints; any other edge to an already enrolled label is a defect.

With no defect, the ordinary edge-resource/birth-triangle incidence graph is a forest with one seed resource per tree, even when distinct seed resources share initial *vertex* labels. A parent-omitting recursive search stays in its own resource tree. There is no repeated invocation of an old type. Also, if two different focus resources list the same type eagerly, their union enrolls all three labels. That triangle would have to be an ordinary birth type connecting these resources; in a forest it cannot be listed again after traversal because the child omits its parent, nor can distinct trees both list it. The same focus resource is not returned to by the forest recursion. Initial seed triangles, if present with another edge, are already defects. Hence it suffices to charge a first defect of the one-/two-root sublist, with the shorter seed, or a long path. Other book roots and their occurrence arrays can be ignored: they are independent of this sublist given $H,\mathcal A$, and none of their history determines how the sublist scans. Using the shorter seed does not remove any actual edge of $H$.

For precision the following is the required bound for each such seed and queried sublist, summed over injective labels $\phi$:
$$
 {\sum_\phi}\ \mathbb E\left[
       1_{\mathcal G}1_{\{\phi(F)\subset H\}}
       \Pr_{\rm ind}(\text{charged defect or long path}
                   \mid \text{sublist positive},H)\right]
         \ \le\ C n^v p^{r_0+1} D^{C_0}.                    \tag{5}
$$
Here $C,C_0$ depend only on the fixed seed/list, not on $k,\theta$. The bound follows by the following direct independent-occurrence witness proof, rather than applying a genuine-array bound under conditioning.

Stop on the first defect, or first invoked path of length $\lceil\log^2 n\rceil$ if earlier. On a noninitial first-defect witness keep the ordinary birth-ancestry path to the newly enrolled endpoint and the ordinary birth-ancestry path to the other endpoint of a chosen extra edge (the latter path can be empty when that endpoint is a seed label). They are in the ordinary root forests, share at most a common stem, and include the final birth. All required labels are distinct except the explicit shared stem and seed intersections. Thus with $j$ distinct nonseed births the witness needs $r_0+2j+1$ distinct edges; for the long-path alternative retain one path without the extra edge and have $j\ge\lceil\log^2 n\rceil$. An initial defect has $j=0$. The abstract shape with at most two paths, marked endpoints and one fork has at most $C^j(j+1)^C$ encodings (each step chooses a focus role and the shared stem and arm lengths are identified). A witness uses at most two selected first-level blocks.

Fix labels and all selected occurrence priorities. In a path interior, necessary prior failures of off-path candidates at the two focus edges give a factor at most $2(1+2Du)^{-1}$ at next child priority $u$; selected candidate factors omitted from that product are bounded below by $1-O(\log D/D)$. Off-path prospective branches are disjoint independent occurrence subtrees. At a fork charge the two monotone arms by sacrificing a bounded number of factors (loss at most a fixed power of $D$), as in the independent-occurrence path estimate of [OpenAI §6.2, Lemma 6.2](https://wcook04.github.io/plectis-atlas/papers/The-Sharp-Terminal-Leave-in-Random-Triangle-Removal-September-25-2026.html). In particular drop all root-level competitor factors: this is the hypothetical selected-block event of (3). The decreasing selected priority order on each path segment integrates to at most
$$
       D^C(C\mu_D)^j/j!,
            \qquad \mu_D=\int_0^1 \frac{du}{1+2Du}
                         =\frac{\log(1+2D)}{2D}.
$$
One can equivalently use the separate factorials for the at most three ordered chains and absorb their multinomial factor into $C^j$. By (3), the same upper bound times $1+O(\log D/D)$ applies under sublist positivity. It is not necessary to impose the stopping event when computing these hypothetical path probabilities; retaining its distinct ordinary labels in the geometric count and retaining necessary path events only enlarges the bound.

Multiply by the prefix-spread bound for the $v+j$ distinct labels and count at most $n^{v+j}$ labelled realizations. Since $D=np^2$, the sum after factoring out $n^v p^{r_0+1}$ is a fixed power of $D$ times
$\sum_{j\ge0}(j+1)^C(CD\mu_D)^j/j!=D^{O(1)}$.
Only logarithmic path lengths up to a fixed multiple of $\log^2 n$ are used in prefix spread. In the long alternative replace $p^{r_0+1}$ by $p^{r_0}$, but the same exponential-series tail starting at $\log^2 n$ is superpolynomially small, so pays the lost $p$. This proves (5).

## 4. Complete the unqueried tips and take the lower first moment

For fixed $H$ on $\mathcal G$, a labelled one-/two-tip support with its anchors fixed can be completed to the remaining $k-m$ tips in at most
$$
        \binom{D(1+O(n^{-c}))}{k-m}
                   \le (1+o(1))D^{k-m}/(k-m)!
$$
ways; interpret the top of the binomial as its integer upper rounding. This is an upper count even if the completion overlaps the witness's extra labels, again requiring no conditioning on a rare prescribed growing prefix book. Union bound a repeated type by the relevant one-/two-root sublists, sum (5), and complete the other tips. The constant number of possible queries of the same support is accounted for in (5). After absorbing fixed orientation factors and using $n^m p^{2m}=D^m$, this gives
$$
 \mathbb E\!\left[1_{\mathcal G}
       \sum_{(A,S)\in\mathcal B^\circ(H)}
            \Pr_{\rm ind}(\mathcal C\mid\mathcal A,H)\right]
       \le O(k^2pD^{C_0})\mathcal N_H=o(\mathcal N_H),         \tag{6}
$$
with $C_0$ enlarged to cover both seed sizes. Choose fixed $\theta$ small enough that $pD^{C_0}\le n^{-c_1}$ for a fixed $c_1>0$. No shape of order $k$ was submitted to the relative prefix-spread hypothesis; the large book population and the extra-tip completion use only the uniform pair codegree.

Let $X=\sum_{|A|=2}\binom{c_{G_*}(A)}{k}$. Equations (1)–(6), and Markov's inequality separately for the removed book count and (6), yield
$$
 \mathbb E[X\mid H]\ \ge (1-o_{\mathbb P}(1))\,
                 \binom n2\frac{(Dq^2)^k}{k!}
         =(1-o_{\mathbb P}(1)) \binom n2\frac{(1/2)^k}{k!}.
                                                               \tag{7}
$$
The last equality uses $k/D=o(1)$. Integrating the lower bound restricted to $\mathcal G$ gives also $\mathbb E[1_{\mathcal G}X]\ge(1-o(1))\binom n2(1/2)^k/k!$; alternatively this follows directly from the expectation versions (1) and (6). By exchangeability, for any one labelled book this proves the annealed lower bound on the *same good event*:
$$
 \Pr\big(K_{2,k}\subset G_*,\mathcal G\big)
                    \ge(1-o(1))(2n)^{-k}.                   \tag{8}
$$
Nothing here gives relative error on each conditional-on-$H$ book probability. It gives an averaged lower bound on the very rare labelled all-positive event, with a typical-host lower conditional first moment. A sharp relative upper for disjoint surviving books, and controlled upper estimates for overlaps, remain necessary before using the second-moment criterion to prove the genuine maximum threshold.

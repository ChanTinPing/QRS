# The lattice law of the largest components outside the genuine giant

**New result, for independent review.** At any fixed supercritical parameter, the largest genuine components outside the giant have a joint Poisson law in their lattice extreme window, including their unoriented unlabelled tree shapes. Their law in total variation agrees with that of the corresponding sample-size independent-edge block conditioned to be triangle-free. The statistic uses only the sampled graph, not the names of the host vertices or the terminal deletion history.

## 1. Statement

Let $G$ be a genuine good terminal host on $n$ vertices, of average degree $D=2e(G)/n$, and $J$ its induced graph on a uniform exact $r$-set. Use the host assumptions of 5363e5ec and the uniform polynomial degree error used in e737aa08: $D\asymp r\asymp\sqrt n$, $\max_x|d_G(x)/D-1|\le r^{-a}$ for a fixed $a>0$, and distinct-pair codegrees at most $B\le r^\zeta$, $\zeta<1/3$. The all-pairs three-step lower bound is used only through the logarithmic remainder of 7d575536. All claims below are conditional on each good host. Define
$$
 \lambda_r=\frac{rD}{n}\longrightarrow\lambda>1,\qquad
 \gamma_r=\lambda_r-1-\log\lambda_r,\qquad
 \kappa_\ell(u)=\frac{\ell^{\ell-2}u^{\ell-1}e^{-u\ell}}{\ell!}.
 \tag{1}
$$
For integers $k=k_r$ with
$$
 x_r=k-\frac{\log r-\tfrac52\log\log r}{\gamma_r}=O(1),
 \tag{2}
$$
record the multiset of all unlabelled components of $J$ of size at least $k$, **excluding the largest component**. Each component retains its unrooted graph shape. Its TV distance to the following independent assembly tends to zero: at every $\ell\ge k$, put $\operatorname{Pois}(r\kappa_\ell(\lambda_r))$ components, and for each independently draw a uniform Cayley tree on $\ell$ labels and erase the labels. There are no non-tree marks in the reference. The same reference works for the corresponding packet of $G(r,p_G)\mid\mathrm{TF}$, where $p_G=D/(n-1)$ is the actual host edge density.

In particular, if $C_2$ is the second-largest component,
$$
 \begin{split}
 \mathbb P\{|C_2|<k\mid G\}
 &=\exp\!\left(-r\sum_{\ell\ge k}\kappa_\ell(\lambda_r)\right)+o(1),\\
 r\sum_{\ell\ge k}\kappa_\ell(\lambda_r)
 &=\frac{\gamma_r^{5/2}e^{-\gamma_r x_r}}
        {\sqrt{2\pi}\lambda_r(1-e^{-\gamma_r})}+o(1).
 \end{split}                                                     \tag{3}
$$
The law is lattice: no continuous centered extreme limit is asserted. The actual $\lambda_r$ in (2) cannot be replaced by its limit without a rate. For every fixed integer $q$, the whole multiset of the top $q$ nongiant components, retaining their unlabelled shapes, also agrees with the triangle-free direct block in TV (ties use the same canonical order of shapes). This last assertion is an iterated large-negative-offset consequence of (2), not an approximation for the complete remainder.

## 2. Uniform relative factorial intensities, before counting shapes

Fix a factorial order $m$, an arbitrary list of labelled abstract trees $T_1,\ldots,T_m$, and sizes $k\le \ell_i=|T_i|\le C\log r$. Draw independent branching walks, one per tree: root each in any role, place its label according to the stationary law $\pi(v)=d_G(v)/(nD)$, and place each child at a uniform neighbor of its parent. Reversibility gives exactly the same law on tree homomorphisms for any choice of root. Each one-role marginal is $\pi\le C'/n$. For $b=\sum_i\ell_i=O_m(\log r)$, any given such ordered homomorphism tuple has weight
$$
             \frac{1+O_m(r^{-a}\log r)}{n^mD^{b-m}}.             \tag{4}
$$
Indeed the root weight is $(1+O(r^{-a}))/n$ and each of the $b-m$ steps has weight $(1+O(r^{-a}))/D$.

The failure events under this law obey uniform, *prior-to-isolation* bounds. For two roles in the same tree, re-root at the first and expose their connecting path. For a collision probability when the roles differ, the final step hits the given first label with probability at most $1/\min_v d_G(v)$. For an extra chord in an **injective** image, the penultimate label is different from the first label (path length at least two). The conditional probability that the last label is a neighbor of the first is then at most $B/\min_v d_G(v)$. If the penultimate label is equal to the first, this case is already excluded by injectivity; the distinct-focus codegree bound is not used there. For roles in different trees, independence of the walks and the stationary one-role marginal give collision probability $O(1/n)$ and edge probability $O(D/n)$. Therefore the total bad mass (including collisions, internal chords, and edges between different trees) is at most
$$
   O_m\!\left(b^2\left[\frac{B+1}{D}+\frac{D}{n}\right]\right)=o(1)
   \tag{5}
$$
uniformly over the tree list. For a *single* tree, the probability of an injective image containing a chord is at most $O(\ell^2 B/D)$ by the same calculation.

For any injective image $X$ of the whole forest, its exterior neighbor union has size
$$
             A_X=bD+O\bigl(bDr^{-a}+b^2(B+1)\bigr),
$$
whether or not there are chords or edges between the trees. This follows by summing the degrees, subtracting overlaps by the distinct-pair codegree bound, and removing the at most $O(b^2)$ incidences inside $X$. The exact selection and exterior-isolation probability is
$$
   \frac{(r)_b}{(n)_b}
     \frac{\binom{n-b-A_X}{r-b}}{\binom{n-b}{r-b}}
           =(1+o(1))(r/n)^b e^{-\lambda_r b}.                \tag{6}
$$
For example, the first ratio has relative log error $O(b^2/r)$; in the second the log error from replacing the exact product by $-rA_X/n$ is $O(b^2/r+b/r)$, using $A_X=O(bD)$, $n\asymp r^2$. Replacing $rA_X/n$ by $\lambda_r b$ adds at most $O(br^{-a}+b^2(B+1)/r)$. Thus the relative error in (6) is uniform on *all* the injective tuples, and in particular does not lose a factor on the rarer chord event. A compatible tuple of images is a tuple of distinct isolated components exactly when the event in (6) holds.

Divide the embedding count by the product of the automorphism counts for a prescribed list of unlabelled shapes. In the order-$m$ factorial moment of the component measure (ordered tuples of distinct components, including when their types repeat), this is the only division. Equations (4)–(6) give, uniformly over all the lists,
$$
 \alpha_m\bigl((\ell_i,\tau_i)_{i=1}^m\bigr)
 =(1+o(1))\prod_{i=1}^m
 \left[
    r\kappa_{\ell_i}(\lambda_r)
    \frac{\ell_i!}{\ell_i^{\,\ell_i-2}|\operatorname{Aut}(\tau_i)|}
 \right].                                                       \tag{7}
$$
The ratio in each bracket is exactly the unlabelled shape law of a uniform labelled tree. No bound involving the number of distinct shapes has been used.

The same calculation controls connected **non-tree** components in the logarithmic range. Overcount one by enumerating all labelled spanning trees of its vertex set, requiring an injective chord, and dividing by $\ell!$. Every connected non-tree has at least one such witness for each naming of its vertices. By the injective-chord version of (5) and the same relative isolation weight (6),
$$
 \mathbb E[N_{\ell,\mathrm{non\text{-}tree}}\mid G]
    \le O(\ell^2 B/D)\,r\kappa_\ell(\lambda_r),
       \qquad k\le\ell\le C\log r.                             \tag{8}
$$
This is a relative *first-moment* bound on the rare population itself. An absolute chord estimate after summing over all possible sets would not give (8).

## 3. Growing shape alphabet and the extreme tail

Take $C$ large enough for the logarithmic remainder theorem, also larger than $2/\inf_{r\gg1}\gamma_r$. With high probability the largest component is linear and the only component exceeding $C\log r$. The target intensity above $C\log r$ is $o(1)$, by Stirling's bound $\kappa_\ell(\lambda_r)\asymp\ell^{-5/2}e^{-\gamma_r\ell}$. For $k$ as in (2), $\Lambda_r=r\sum_{\ell\ge k}\kappa_\ell(\lambda_r)=O(1)$. Summing (8) gives $o(1)$, so it is enough to compare the tree packet on $[k,C\log r]$ to the restriction of the reference.

For clarity, (7) implies joint TV even for this growing alphabet. Write $\nu_r$ for its reference intensity measure; its mass is bounded, and for every fixed $m$, $\|\alpha_m-\nu_r^{\otimes m}\|_1=o(1)$. For a fixed ordered list of $j$ types, its Janossy measure counts ordered $j$-tuples of distinct packet members only on the event that the total packet size is $j$. Expand the latter restriction by inclusion-exclusion over all additional distinct members, dividing by the factorial of the additional tuple length. Truncate between two consecutive Bonferroni orders $L,L+1$. After summing over the ordered base types, the remainder bound is at most
$$
 \frac{\mathbb E[(N)_{j+L+1}]}{(L+1)!},
$$
where $N$ is the packet size; the same bound for the reference has numerator $\nu_r(\text{all})^{j+L+1}$. For fixed $j,L$, (7) bounds the first numerator by $(1+o(1))\nu_r(\text{all})^{j+L+1}$. Comparison at the finitely many retained orders costs $o(1)$ in the summed Janossy norm. For each fixed $j$, let $r\to\infty$ and then $L\to\infty$; divide by $j!$ to pass from ordered lists to bags. Finally bound $\mathbb P(N>J)$ on either side by the bounded first moment over $J$ and let $J\to\infty$. This proves the whole packet TV assertion. It does not require coordinatewise convergence of $\nu_r$.

For (3), Stirling gives $r\kappa_k(\lambda_r)=(1+o(1))\gamma_r^{5/2}e^{-\gamma_r x_r}/(\sqrt{2\pi}\lambda_r)$. For a fixed excess $j\ge0$ the intensity ratio tends to $e^{-\gamma j}$, and these ratios are bounded by $C'e^{-c j}$ uniformly, so the lattice sum gives $1/(1-e^{-\gamma_r})+o(1)$. In particular the reference packet at any fixed offset has the stated no-member probability. For the $q$-component assertion, choose $k$ at offset $-A+O(1)$, compare packets, and then let $A\to\infty$. Their mean grows uniformly at least as a positive multiple of $e^{\gamma A}$, so fewer than $q$ members is negligible in that iterated limit.

## 4. The direct comparison and the triangle-veto normalization

For ordinary $G(r,p_G)$, the fixed-supercritical component theorem gives a single linear giant and all other components of size $O(\log r)$ whp, for example from [Erdős and Rényi's component theorem](https://combinatorica.hu/~p_erdos/1960-10.pdf) and the binomial edge-count representation. For a prescribed ordered list of trees, explicitly require the $b-m$ positive edges and all other edges incident to its slots to be absent. Its independent-edge probability is $p_G^{b-m}(1-p_G)^{b(r-b)+\binom{b}{2}-(b-m)}$. Multiplying by $(r)_b/\prod_i|\operatorname{Aut}(\tau_i)|$ gives (7) with $rp_G$ for $\lambda_r$, uniformly in the lists. Here $rp_G-\lambda_r=O(1/n)$, so even the log-window relative error from using (1) is $o(1)$. To bound non-trees, use the same spanning-tree overcount as above, now requiring at least one of $O(\ell^2)$ unused edges (union bound $\ell^2 p_G$) and no exterior edge. The isolation probability differs from the induced-tree factor by $1+o(1)$.

Given a planted list of isolated tree components on $b=O_m(\log r)$ slots, the untouched graph is exactly $G(r-b,p_G)$ and every triangle is in this graph. Its no-triangle probability tends to $e^{-\lambda^3/6}$ uniformly over $b=O_m(\log r)$, as does the original no-triangle probability. To see this, the fixed triangle factorial moments are those of a Poisson variable of mean $\lambda^3/6$: disjoint triangles give the main term, and each overlapping tuple of distinct triangles has fewer vertices than edges in its overlapping part and is $o(1)$. Thus conditioning on triangle-freeness multiplies each relative term of (7) by $1+o(1)$, not by an unknown factor on a small-probability event. The bad event in the logarithmic remainder and the summed non-tree estimate remain $o(1)$ upon division by the positive limiting veto probability. The Janossy argument applies under this conditioned law too.

This is a joint comparison of the rare largest *nongiant* trees, not of the full remainder or the full giant. It does not assert joint independence of the giant's extreme kernel chains and the nongiant packet, nor a version with $\lambda_r\downarrow1$.

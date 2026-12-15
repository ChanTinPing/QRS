# Positive C4 soft weight condenses on the unrestricted exact-size fiber

Private JSP-000960. This uses a bounded degree/size test and no signed cross-score tail, root-color approximation, or normalization of the true four-cycle statistic.

Let $\mathcal F_{n,m}$ be the labeled triangle-free $m$-edge graphs with each degree congruent to $n-1\bmod2$, with $m\equiv\binom n2\bmod3$. Fix $p=m/\binom n2$, and sum the signed $\prod_{e\in C}(A_e-p)$ over unordered unoriented simple four-cycles $C$ of the complete graph. Call this $T_4$; counting each twice instead only changes the absolute constants below. On this fiber put
$$
             Q_{n,m}^{\beta_n}(G)\ \propto\
                       \exp\!\left(\frac{\beta_n}{\sqrt n}T_4(G)\right).
 \tag{1}
$$
If $m/n^{3/2}$ lies in any fixed positive compact interval and
$$
                          \beta_n>0,\qquad
                          \frac{n\beta_n}{\log n}\longrightarrow\infty ,
 \tag{2}
$$
there is a constant $c>0$ such that $T_4(G)\ge c n^3$ and $\Delta(G)\ge c n^{3/4}$ with probability $1-o(1)$ under (1), uniformly in all such admissible $m$. The true terminal graph has $\Delta=O(\sqrt n)$ whp, by the reviewed uniform terminal degree theorem. Thus the bounded test $\{\Delta\le n^{5/8}\}$, intersected with the true typical edge-count band, separates by TV tending to one even if the candidate mixes over $m$ arbitrarily. The statement also holds with the same chosen $\beta_n$ depending on the layer, if (2) holds uniformly on the band. In particular every fixed positive field has this obstruction. The exponent in (1) is essential to the indicated field scale; no assertion about smaller positive fields or negative fields is made here.

## 1. An exact admissible concentrated graph

For even $n$ take the largest odd integer $a$ with
$$
                       a^2+(n-2a)/2\le m .
$$
Use the complete $K_{a,a}$ on $2a$ labels, and a perfect matching on the other labels. Every degree is odd. The deficit $m-[a^2+(n-2a)/2]$ lies between zero and $4a+1$, the latter by comparing the next odd $a+2$. For each remaining missing edge choose a separate block of four matching labels (two matched edges) and replace those two edges by $K_{1,3}$ on the same labels. This adds one edge, preserves odd degrees and triangle-freeness, and does not touch the core. There are $\lfloor(n-2a)/4\rfloor$ available blocks, enough since $a\asymp n^{3/4}=o(n)$.

For odd $n$, take the largest even $a$ with $a^2\le m-12$, and again take $K_{a,a}$. The deficit $d=m-a^2$ satisfies $12\le d=O(n^{3/4})$. Write $d=4s+5t$ with nonnegative integers: choose $t\in\{0,1,2,3\}$ congruent to $d\bmod4$, then $d-5t\ge0$ for every $d\ge12$. Add disjoint copies of $C_4$ and $C_5$ on $d$ of the remaining available labels and leave the rest isolated. This is triangle-free, all degrees are even, and the edge count is exactly $m$.

In both cases the edge residue is automatic from the exact chosen $m$, the maximum degree is $a=O(n^{3/4})$, and the bipartite core alone has $\binom a2^2\asymp n^3$ ordinary 4-cycles.

## 2. Centering does not remove the concentrated reward

For any fixed graph a four-cycle term is negative only when it contains one or three missing edges. A cycle with three positive edges is bounded in number by the count of (ordered) present length-three paths, at most $2m\Delta^2$, and a cycle with one positive edge is bounded in number by $C m n^2$. All other terms are nonnegative. On the graph just constructed,
$$
              T_4 \ \ge\
            (1-p)^4\binom a2^2
                  -C\bigl(p\,m\,\Delta^2+p^3m n^2\bigr)
                  \ \ge\ c_0 n^3.
 \tag{3}
$$
The negative error terms are $O(n^{5/2})$ and $O(n^2)$, uniformly over the fixed positive compact band of $m/n^{3/2}$.

Conversely for every graph in that band let $A$ be its adjacency and $P=A+pJ$, with $J$ the all-ones matrix. Absolute products of distinct centered-edge factors are dominated by the corresponding nonnegative products of $P$. Allowing all closed walks can only enlarge the upper bound, which gives
$$
       |T_4|\le \operatorname{tr}(P^4)
             \le \|P\|_{\mathrm{op}}^2\operatorname{tr}(P^2)
             \le C(\Delta+pn)^2(2m+p^2n^2)
             \le C(\Delta+\sqrt n)^2 n^{3/2}.
 \tag{4}
$$
This works with $pJ$ on the diagonal because only a nonnegative upper bound is used. In particular $T_4\ge c_0 n^3/2$ forces $\Delta\ge c_1 n^{3/4}$.

## 3. The fiber entropy is too small

At each exact $m$ the counting normalizer of (1) is at least $e^{\beta_n c_0 n^3/\sqrt n}$ by (3). The entire fiber has at most $\binom{\binom n2}{m}\le \exp(C n^{3/2}\log n)$ elements. Thus
$$
 Q_{n,m}^{\beta_n}(T_4\le c_0 n^3/2)
       \le \exp\!\left(C n^{3/2}\log n
                      -\frac12 c_0\beta_n n^{5/2}\right)
                       =o(1).
 \tag{5}
$$
This implies the degree test and handles arbitrary mixing: outside the chosen typical edge-count band the test is defined to fail, while inside it the bound is uniform. In the true process the band and the degree test both hold with probability tending to one. No use has been made of a single-pair law or limiting conditional mean inside a typical geometry.

A further uniformly bounded potential per unordered vertex pair, included with bounded soft coefficient divided by $\sqrt n$, has total exponent oscillation $O(n^{3/2})$ and does not change (5). By contrast a **hard** near-regular/max-degree support cutoff would delete the witness in §1; an additional **hard** availability constraint may also exclude it. The conclusion concerns the unrestricted fiber (1). It does not settle fitted models that impose one of those extra restrictions or have smaller fields outside (2).

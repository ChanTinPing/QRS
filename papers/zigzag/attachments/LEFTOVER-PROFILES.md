# Zigzag VI. Large intersections without conditioning the missing slots

This gives an alternative near-identity and middle-overlap proof for the cap comparisons of [HHKK §§3–5](https://hexagonmath.org/pdf/2611.00582v1). It uses the profile and overlap viewpoint of [Heckel–Panagiotou §§4,6,7](https://arxiv.org/pdf/2306.07253v3). In particular two residues can be different. We do **not** condition the first partition on its missing vertices having fallen into the leftover slots. The exponential-moment bound on the class gap gives enough absolute leftover loss to pay for changing the larger matching, even if none of this missing-vertex probability is used.

## 1. Profiles

Write $L=\log n$, $A=2/\log2$, and $u_0(x)=\alpha_0(x)-1-A=A\log(x/(A\log x))$ with the notation of [IV](ZIGZAG.md). All logs without a base are natural. We use profiles of $k$ classes on $x\asymp n$ vertices, of cap $c=\alpha_0(n)-O(1)$ and mean $x/k=c-D$. Set $D_*=c-u_0(x)$. The permitted ranges, up to $o(1)$, are:

1. Lower phases: $D=(A-1-\delta+w)/(1-w)$, $D_*=A-1-\delta-A\log(1-w)$ where $0\le\delta\le1/3$, $0\le w\le.05$. Thus $1.55<D,D_*<2.04$ and $(D_*-D)/A<.007$. Indeed $D_*-D\le\delta w/(1-w)$. This is the range in IV for $x=n-bs-at$ with $w=bs/n$, $\delta=\phi$, $at=o(n)$; also at either endpoint use $w=\delta=0$ in the limit with the label size chosen as in HHKK §6.
2. Upper phases: $D=D_*=A-\delta$ with $1/3\le\delta\le1$, hence $1.88<D,D_*<2.56$. This is cap $a-1$ with $x=n-o(n)$ and $x/k=u_0(x)+o(1)$.

Let $d_i=i!2^{\binom i2}$, and take the tilted law $\pi_i\propto e^{iy}/d_i$, $1\le i\le c$, with mean $x/k$. The exponent uses the integer index $i$. Use the following rounded profile $(k_i)$: round down $k\pi_i$ for $i\le c-2$, and determine $k_c,k_{c-1}$ by the exact sum and mean constraints. The two adjusted counts differ from $k\pi_i$ by $O(L^2)$ and are positive for large $n$ by the bounded centered tilt in IV. Consecutive downward ratios $i2^{i-1} e^{-y}$ give uniformly Gaussian upper tails in $c-i$, and the smallest occurring class size is at least $c-C\sqrt L$ for a fixed $C$. With $P=x!/\prod_i k_i!(i!)^{k_i}$, $f=\sum_i k_i\binom i2$, set
$$
                   E=P\,2^{-f}=\frac{x!}{\prod_i k_i!d_i^{k_i}}.
                                                                    \tag{1}
$$
Then $\log E=L_0(x,k,c)+O(L^3)$ with $L_0$ in IV. This follows by Stirling and $kD_{\rm KL}((k_i/k)_i\Vert\pi)=O(L^2)$: rounded-down terms give nonpositive contributions and the two adjusted terms are bounded above by $O(L^2)$ in total. An arbitrary profile of the right sum and mean has $\log E\le L_0+O(L^2)$.

Here is an exponential-moment estimate used below. With $G$ the gap $c-i$ of a uniform class of our rounded profile, one has
$$
 \mathbb E 2^G\le 1.6\cdot 2^D,\qquad
 \Pr(G=0)\le\begin{cases}.27&\text{lower},\\ .15&\text{upper}.\end{cases} \tag{2}
$$
To check it pass to any limit along which the centered tilt converges. By the ratios and the Gaussian bound the limiting gap $r\ge0$ has masses proportional to $v_r=2^{-(r-\zeta)^2/2}$, with convergence also of exponential moments. Its mean is the limiting $D$ and increases with $\zeta$. At $\zeta=1$ the mean is below $1.25$ and mass at zero below $.27$; at $\zeta=1.7$ they are below $1.81$ and $.15$ respectively. For example sum through $r=8$ and bound the remaining weights by the geometric tail from $v_9$ with ratio $.01$. Thus the two mass bounds hold with slack. For $\zeta\ge1$ the normalizer on $r\ge0$ exceeds 2, by the nearest integer and its neighbors. The full integer Gaussian has mean within $.001$ of $\zeta$: its periodic normalizer divided by $\sqrt{2\pi/\log 2}$ is
$1+2\sum_{j\ge1}e^{-2\pi^2 j^2/\log 2}\cos(2\pi j\zeta)$
by integration of its Fourier coefficients, and its log derivative divided by $\log2$ is the mean displacement. Discarding negative integers can only increase the mean. Consequently
$\mathbb E2^G=2^{\zeta+1/2}(1+v_{-1}/\sum_{r\ge0}v_r)\le 2^{D+.501}(1+1/8)<1.6\cdot2^D$
in the limit.

## 2. A one-partition restriction valid across residues

Suppose a first partition $\pi$ has been exposed as proper on its residue. In the weighted law assume that conditioning on this event leaves a product law with independent fair free edges or a law dominating it in present edges. Pairs inside classes of $\pi$ and pairs of a hole graph $H$ are already absent. In the product comparison $H$ is empty. In the true-label comparison [V](TRANSITION-AVOIDANCE.md), $H$ is the known hole graph and the remaining law dominates the fair law by Harris. Only require the restriction for possible independent classes containing at most **one** pair from $H$; all competing classes used there meet this requirement.

We may discard $o(1)$ of the first mean so that any competing retained partition $\pi'$ of the same profile, on any other residue, has the following property when the restriction is imposed on **both** partitions:
$$
 \begin{gathered}
 \text{outside identical classes there are at most }2L^3
 \text{ cells larger than }C_1\sqrt L,\\
 \text{each such cell misses at most one point of either class.}       \tag{3}
 \end{gathered}
$$
The cells are the intersections of classes with classes, and $C_1$ is a sufficiently large fixed constant. The discarded part can be specified by increasing restrictions in the free present edges, applied before any upper truncation on the weight.

Indeed, for a possible independent class of size $u\in[c-C\sqrt L,c]$, let $j$ be its largest intersection with a first class. Points outside the first residue do not contribute to the intersection. If $j>.8c$ and $r=u-j\ge2$, a union bound gives at most
$2k\binom cj n^r 2^{-jr}$
for these witnesses. This tends to zero after summing, since $\binom cj\le c^{r+C\sqrt L}$ and $2^{-j}\le n^{-1.6+o(1)}$. The factor two allows the single hole. If $C_1\sqrt L<j\le.8c$, start with the unrestricted mean $\binom nu2^{-\binom u2}\le n^{O(1)+ (C+o(1))\sqrt L}$ by consecutive size ratios. For a uniform $u$-set, sum over the disjoint groups of $i\ge2$ vertices actually falling in a common first class. Each group contributes at most
$$
 \binom ui k (c)_i\,2^{\binom i2}/n^i\le n^{1-(.2-o(1))i}
 \qquad (2\le i\le .8c)
$$
with a joint denominator correction $1+o(1)$; the exact expression is $n^{1-i+o(1)}$ at bounded $i$. Hence the exponential series of all groups is bounded, and requiring one group larger than $C_1\sqrt L$ beats the unrestricted mean for $C_1$ large. This excludes the middle range. Finally, the expected number of possible competing classes taking all but at most one point of a first class and adding one exterior point is at most $2n\sum_i k_i(i+1)2^{-(i-1)}=O(L^2)$ by (2). Markov bounds their number by $L^3$ with high probability. Applying these two restrictions in both directions gives (3), since a nonidentical large cell must add an exterior point in one direction.

## 3. Exact residual factor and slot cost

Consider two fixed residues $V,V'$ of size $x$. Write $h$ for the total vertices in identical classes, $z=h/x$, $\tau=1-z$, $y=\tau x$, and $\ell_i$ for the number of identical classes of size $i$. The leftover class counts are $r_i=k_i-\ell_i$ with $r=\sum r_i$. Write $E_{\rm res}=y!/\prod r_i!d_i^{r_i}$, equal to 1 when $y=0$, and
$$
                     U(\ell)=\Big(\prod_i\binom{k_i}{\ell_i}\Big)E_{\rm res}.
$$
In particular
$$
             U(\ell)/E=\frac{1}{(x)_h}\prod_i
                        \frac{(k_i)_{\ell_i}^2 d_i^{\ell_i}}{\ell_i!}. \tag{4}
$$
This equals the usual extracted-cell expression; using $U$ directly instead of $U/E$ will be important at near equality.

Fix the first partition, choose its identical classes in at most $\prod\binom{k_i}{\ell_i}$ ways, and ignore impossible choices if a class is not available on $V'$. The second residue has $y$ unassigned points and profile $(r_i)$. For cells outside the identical classes let $g_0$ be the number of common internal pairs. Summing $2^{g_0}$ over uniform placements obeying (3) costs at most the following multiplicative factors over the unweighted number of placements:
$$
 \begin{cases}
        \exp(O(L^5)) &y\ge n^{.01},\\
        \exp(O(L^5+y\sqrt L)) &0\le y<n^{.01}.
 \end{cases}                                                       \tag{5}
$$
For either size the exceptional cells in (3) contribute at most $O(L^5)$ to the log. For small $y$, each remaining vertex has at most $C_1\sqrt L$ partners. Otherwise designate the actual disjoint nontrivial cells of size at most $C_1\sqrt L$. A cell of size $i$ has summed activity at most $y^2\binom ci(c)_i 2^{\binom i2}(e/y)^i$. This follows by choosing a row and column, then row points and column slots, with $(y)_t\ge(y/e)^t$ for the joint denominator of all $t$ assigned points. Overlap of row or column choices only restricts assignments. At $i=2$ the bound is $O(L^4)$; for $i\ge3$ it sums to $o(1)$ since $y\ge n^{.01}$. The exponential series proves (5). Ignoring exceptional cell locations here is legitimate: on every retained placement their entire weight has already been bounded pointwise.

Thus, after fixing one proper partition under the dominating law in §2, the sum of the probabilities of the second proper partitions with extraction $\ell$ and (3) is at most
$$
                U(\ell)\, 2^r \times\text{the factor in (5)}.       \tag{6}
$$
Indeed each residual class pays all its internal pairs except those already forced by first cells and at most one extra hole per class. No uniformity of the first partition is needed, and there is no factor for where $V\setminus V'$ lies in it.

## 4. Quantitative losses

For $z\ge L^{-3}$ and $\tau\ge.01$ we have, with an absolute $c_0>0$,
$$
                   U(\ell)/E\le\exp(-c_0 zx).                      \tag{7}
$$
For $0\le\tau\le.01$ we have
$$
 U(\ell)\,2^r\times\text{the factor in (5)}
                  \le\exp\{O(L^5)-2y\}.                            \tag{8}
$$
The distinction between (7) and (8) is essential when $E$ itself is exponentially small.

We give the details. For $z\in[L^{-3},.5]$ use (4) with $(k_i)_{\ell_i}\le k^{\ell_i}$ for one of its two factors, and the other as a binomial after division by $\ell_i!$. The total binomial entropy is $O((h/L)\log(e/z))=o(h)$, since all sizes are $c-O(\sqrt L)$. Uniformly in occurring sizes $i$,
$$
                   \frac{\log(kd_i)}{i}-\log x
                       =-1+\frac{D_*-(c-i)}A+o(1).
$$
This follows from Stirling and $\log u_0(x)+u_0(x)/A=\log x+o(1)$. Thus
$$
 \frac1x\log(U/E)\le \tau\log\tau+
       \big(zD_*-(z-p_0)_+\big)/A+o(z),                             \tag{9}
$$
where $p_0=.27$ in the lower and $.15$ in the upper case. Here $ck_c/x\le p_0$ eventually by the strict slack in (2). The right-hand main term is strictly negative with a linear margin in $z$: it is convex on each side of $p_0$, equals zero at zero, and is negative at $p_0,.5$ even using $D_*=2.04,2.56$ respectively.

For $y>0$ let $\bar i=y/r$ and let $\bar G=c-\bar i$ be the remaining mean gap. By (2) and Jensen,
$$
              \bar G\le D+\log_2(1.6/\tau)+o(1),                    \tag{10}
$$
uniformly, because $r/k=\tau(1+O(1/\sqrt L))$. Stirling, convexity of $i\log i$ and $i(i-1)$, and $\prod_i r_i!\ge (r/(ec))^r$ give
$$
 \begin{split}
 \frac1y\log E_{\rm res}
 &\le\log(y/\bar i)-(\bar i-1)/A
     -\log(y/\bar i)/\bar i+O((\log c)/\bar i+(\log y)/y)\\
 &\le \log\tau+(\bar G-D_*)/A +o(1+|\log\tau|).                    \tag{11}
 \end{split}
$$
Here $\bar i=c-O(\sqrt L)$ and $y\ge c-O(\sqrt L)$ whenever nonzero. For the full profile $\log E/x=(D-D_*)/A+o(1)$ by the same Stirling expansion, now with bounded gap variance and class entropy at most $\log c$. The binomial term for $U$ is at most $r\log(ek/r)=O(y(1+|\log\tau|)/L)$.

For $\tau\in[.01,.5]$ this gives
$$
           x^{-1}\log(U/E)\le (\tau/2)\log(1.6\tau)
                      +(1-\tau)(D_*-D)/A+o(1).
$$
The right side is strictly negative uniformly, by convexity and the values at the two endpoints with $(D_*-D)/A\le.007$. This proves (7). Finally for $\tau\le.01$, $y>0$, the bound on $y^{-1}\log U$ is
$$
                \tfrac12\log(1.6\tau)+.007+o(1+|\log\tau|).
$$
At $\tau=.01$ the main term is less than $-2.06$. The $2^r$ cost is $e^{O(y/L)}$, and the $y\sqrt L$ term in (5) only arises where $|\log\tau|>.99L$. This proves (8), including the trivial case $y=0$.

## 5. Paying for the larger matching

In the lower and mixed regimes delete from the matching menu all size-$b$ labels in close hulls; keep full size-$a$ hulls in the mixed case. The conditioning on labels does not change. For the endpoint convention interpret $b$ as the single label size with $\alpha_0-b=1+o(1)$. The geometry in [V §2](TRANSITION-AVOIDANCE.md) holds with the same upper bounds when $m\le n^{4/3+o(1)}$ and $2^b=n^{2+o(1)}$; in particular every ordinary pair-overlap component has at most three labels, and a hull has no outside pair-overlap. Thus a list of $2j$ distinct retained labels from two matchings costs at most $2^{O(j)}$ times its product probability: each ordinary label shares at most two pairs with the others, and full hulls share none. This bound is applied to **fixed** lists having the required intersections before dropping the intersection restrictions in numerical counts.

With high probability, two different matchings of the same type $(s,t)$ in the cutoff range, differing in $j$ labels on each side, leave residues satisfying
$$
                     |V\setminus V'|\ge bj/2.                       \tag{12}
$$
Indeed remove the common labels; the bare product count has two independent uniform unions, each of size between $bj$ and $(b+1)j$. A failure requires at least $bj/2$ common points. With $v=(b+1)j/n\le.05+o(1)$ the union bound at a fixed $j$ is at most
$$
 (C n^{4/3+o(1)}/j)^{2j}\,2^{(b+1)j} v^{bj/2}.
$$
The matching requirements may be retained within each union, shortening the number of realizations but preserving uniformity. The log per $bj$ is at most
$(2/3)/A+\log 2-(1/2-o(1))\log(1/v)+o(1)$,
strictly negative with a uniform margin. Summing gives (12). This applies to all type choices without an extra union over common labels. In the upper regime where the matching menu contains only $a$-labels with mean count $n^{\delta+o(1)}$, $\delta<1$ fixed, the same conclusion with $a$ in place of $b$ follows since with high probability no two labels have even a pair in common and $v=o(1)$.

For a fixed first matching the number of choices at distance $j$ is at most $n^{(8/3+o(1))j}$ in all these cases. Every differing vertex of the first residue must be outside the identical classes, so $y\ge bj/2$. The loss $\exp(-2y)$ in (8) therefore pays this enumeration strictly, since $b=(A+o(1))L$ and $A>8/3$. There are only $\exp(O(L^2))$ possible extractions. Formula (6) implies that, given any retained proper first partition under the dominating law, the total expected number of qualifying second proper partitions with $z\ge.99$, over **all** second matchings of that type, is bounded by $\exp(O(L^5))$. For $.99\ge z\ge L^{-3}$ its bound per matching is $E\exp(-\Omega(n/L^3))$: in (6) one can here omit the $2^r$ factor in the product graph, and in the hole graph replace it by $2^{n^{2/5}}$ using admissibility.

Consequently a further upper truncation of the second weight can be inserted pointwise and paid against the mean margin; no Harris monotonicity of the truncation itself is required. All uses of domination refer to the **untruncated** law.

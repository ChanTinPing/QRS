# Zigzag I. Counting disjoint labels up to the feasibility edge

Throughout this note $b=(A+o(1))\log n$ with $A>0$ constant, and $T=n^{1+\phi+o(1)}$ with a fixed $0<\phi<1/2$. The $T$ labels are independent uniform $b$-subsets of $[n]$, indexed even if repeated. This is **not** a claim of independence of the independent sets of a random graph; their transfer will be separate. All logarithms are natural. Write $L=\log n$.

Denote by $M_s$ the number of $s$-subsets of the indices with disjoint labels, called matchings. Set
$$
 P_s=\frac{(n)_{bs}}{(n)_b^s},\qquad
 q_s=P_{s+1}/P_s=\frac{(n-bs)_b}{(n)_b},\qquad
 f(s)=\log\mathbb E M_s=\log\binom Ts+\log P_s.
$$
Here $(\cdot)_j$ is a falling factorial. For $w=bs/n$ in a fixed compact subset of $[0,1)$, uniformly,
$$
 \begin{aligned}
 f(s)/n&=(\phi/A)w-g(w)+o(1),&
 g(w)&=w+(1-w)\log(1-w),\\
 \log q_s&=-d(w)L+o(L),& d(w)&=-A\log(1-w).
 \end{aligned}                                                       \tag{1}
$$
Indeed $\log P_s=-ng(w)+O(b+\log n)$ by Stirling, and $\log\binom Ts=s\log(T/s)+O(s)$ for $s>0$. Also
$$
 f(s+1)-f(s)=\log[(T-s)q_s/(s+1)]
                   =(\phi-d(w)+o(1))L                              \tag{2}
$$
uniformly away from $w=0,1$.

Assume $\phi<A$, as holds in our application. Let $w_*\in(0,1)$ solve $g(w_*)/w_*=\phi/A$, and let $s_0$ be the largest integer $s$ with $bs\le n$ and $f(s)\ge0$. The increments in (2) are decreasing, and (1) gives $bs_0/n\to w_*$ and $0\le f(s_0)=O(L)$. Crucially,
$$
                           d(w_*)>2\phi.                             \tag{3}
$$
In fact $g(w)/w$ is the average of $-\log(1-x)$ over $[0,w]$ and this strictly convex graph lies strictly below its endpoint chord in the interior.

## 1. A weighted estimate

Fix a constant $0<W<1$. Write $S=\lfloor Wn/b\rfloor$ and take any deterministic real sequence $\ell_0,\ldots,\ell_S$ satisfying, with constants independent of $n$,
$$
                      e^{\ell_{s+1}-\ell_s}q_s\asymp n/(bT),
                                    \qquad 0\le s<S.                \tag{4}
$$
Let
$$
 F=\log\sum_{s=0}^{S} e^{\ell_s}M_s,\qquad
                  B=\max_{0\le s\le\min(s_0,S)}[f(s)+\ell_s].
$$
For all sufficiently small fixed $\eta>0$ we prove
$$
 \Pr\{F<B-n^{1-\phi+\eta}\}\le
                   \exp(-n^{1-2\phi+\eta}),                         \tag{5}
$$
eventually. Moreover, for a constant $c>0$, except with probability at most $2\exp(-n^{1-2\phi+\eta})$, the conditional probability of $s<c n/b$ under the distribution assigning each matching mass proportional to $e^{\ell_s}$ is at most $\exp(-c n/b)$. All estimates hold along every sequence satisfying the given asymptotic assumptions, in particular uniformly if $T$ varies inside a specified shrinking relative window around such a sequence.

For the deterministic maximization, (4) gives
$$
             \exp\{(f+\ell)(s+1)-(f+\ell)(s)\}
                              \asymp\frac{n}{b(s+1)}.               \tag{6}
$$
Consequently every maximizer $\hat s$ has $b\hat s/n$ bounded below by a positive constant; in addition weights for $s$ below a sufficiently small constant times $n/b$ have annealed sum at most $\exp(B-c' n/b)$ for some $c'>0$. This follows by taking the ratio in (6) above 2 on an initial segment of length a fixed positive multiple of $n/b$. Markov and (5) then imply the small-size assertion, decreasing $c$ if needed.

Choose
$$
       s=\min\{\hat s,\ s_0-\lceil n^{1-\phi+\eta/4}\rceil\}.
$$
By (6), $f(s)+\ell_s\ge B-O(n^{1-\phi+\eta/4})$. For the following proof pass to any subsequence along which $bs/n\to w\in(0,w_*]$. We will find a count $M_s'\le M_s$ satisfying
$$
 \begin{aligned}
      \log\mathbb E M_s' &\ge f(s)-o(n^{1-\phi}),\\
 \log\frac{\mathbb E(M_s')^2}{(\mathbb E M_s')^2}
                         &\le n^{1-2\phi+o(1)} .                    \tag{7}
 \end{aligned}
$$
We use the ordinary count for $w<w_*$ and **maximal** matchings of this size for $w=w_*$. The latter means that no extra label disjoint from the matching is available, not that its size is maximum.

## 2. Pair counting

For two uniform independent index subsets of size $s$, let $j$ be their intersection size. Conditional on those indices, the probability of both being matchings is $P_s^2/P_j$. Indeed impose disjointness on the shared $j$ labels, then complete the two arms independently in the complement of their $bj$ vertices. The basic terms in the ordinary relative second moment are
$$
              Q_j=\Pr(|I\cap I'|=j)/P_j
                       \le\binom sj^2 e^{-f(j)}.                  \tag{8}
$$
The inequality is the union bound on possible shared slots; equivalently take the expected number of $j$-subsets of $I\cap I'$.

For $w=w_*$ write $u=q_s=n^{-d(w_*)+o(1)}$. Maximality multiplies the mean by $(1-u)^{T-s}$, proving the first of (7) by (3). For the relative second moment, condition on both matchings as above. On the two uncovered vertex sets let $v$ be the probability that an independent random label fits into *both*. To each $Q_j$ attach the conditional expectation of
$$
   \mathbf 1_{\mathcal E}\,
         \frac{(1-2u+v)^{T-2s+j}}{(1-u)^{2(T-s)}},                 \tag{9}
$$
where $\mathcal E$ requires every exclusive label of each arm to intersect the other matching. This formula is exact by independence of the unused labels. A crude upper bound on the ratio is $\exp(O(Tu))=\exp(o(n^{1-\phi}))$.

### 2.1 Small intersections

For $j\le n/L^2$, $\log(1/P_j)=O(b^2j^2/n)=O(j)$. With $R=s^2/T=n^{1-\phi+o(1)}$, $Q_j\le(eR/j)^j/P_j$ for $j>0$. Thus the sum of $Q_j$ over $j\le n/L^2$ is at most $\exp(n^{1-2\phi+o(1)})$: up to a sufficiently large constant multiple of $R$ use $O(b^2R^2/n)$ for the log denominator and beyond it use the geometric tail.

In the maximal case the common uncovered size, divided by $n$, is $(1-bs/n)^2+o(1)$ with exceptional probability at most $\exp(-\Omega(n/L))$, uniformly in this range. Indeed the two exclusive unions are independent uniform subsets of the complement of the shared vertices, and one uses the hypergeometric bound at tolerance $n/\sqrt L$; the shift of the conditional mean is $O(bj)=O(n/L)$. Hence $v\le n^{-2d(w_*)+o(1)}$ off the exceptional event. The log of the ratio in (9) is bounded above by
$$
     O(su+T u^2+T v)=o(n^{1-2\phi})
$$
there, by (3). On the exceptional event its crude bound is absorbed by the exceptional probability. This proves the required estimate for these terms.

### 2.2 Intersections away from the feasibility edge

For $n/L^2<j\le s$ with $bj/n$ bounded away from $w_*$ on the left, $\log Q_j\le-\Omega(jL)$ uniformly. One way to see this is to bound
$$
                  -\log P_j\le n g(bj/n)+O(L).
$$
The strict increase of $g(x)/x$ saves a fixed multiple of $jL$ against the term $(eR/j)^j$. This covers all remaining terms for $w<w_*$, and (9)'s crude bound is harmless when used. For $w=w_*$ it remains to treat $bj/n$ in a sufficiently small fixed left neighborhood of $w_*$.

### 2.3 Intersections near the feasibility edge

Write $t=s-j$. By (3), after choosing this neighborhood sufficiently small, $\prod_{k=j}^{s-1}q_k\le n^{-(2\phi+\kappa)t}$ for a fixed $\kappa>0$. The exact unfiltered ratio here is
$$
       Q_{s-t}=e^{-f(s)}\binom st\binom{T-s}t P_s/P_{s-t}.            \tag{10}
$$
The $t$ exclusive labels of the second arm are uniform disjoint $b$-sets avoiding the shared vertices. For $\mathcal E$ they must all hit the $bt$ vertices of the first exclusive arm. Exposing them in sequence, the conditional probability of this is at most
$$
                          (C b^2t/n)^t,                            \tag{11}
$$
since the available domain always has at least $n-bs=\Omega(n)$ points. Hence, including (9) and with the natural convention at zero, the contribution is at most
$$
  \exp\{-f(s)+O(Tu)\}\,
            \left(\frac{n^{1-\phi-\kappa+o(1)}}{t}\right)^t .
$$
Its last factor is at most $\exp(o(n^{1-\phi}))$ uniformly by maximizing $x\log(y/x)$. But (2), (3) and the inset of our chosen $s$ from $s_0$ give $f(s)\ge c'' L n^{1-\phi+\eta/4}$ for large $n$. The contribution is negligible. This proves (7).

## 3. From exponentially small probability to typical log size

Removing index $i$ decreases $F$ by a nonnegative amount $\Delta_i=-\log(1-p_i)$, where $p_i$ is its inclusion probability under the weighted matching law. The relative contribution from matchings using $i$ compared with those not using it is at most $\max_{s<S}\exp(\ell_{s+1}-\ell_s)$, by deleting this label. Thus $\Delta_i\le C L$ by (4) and $W<1$. For $p_i\le1/2$ also $\Delta_i\le2p_i$. Consequently
$$
                  \sum_i\Delta_i^2\le O(L^2)\sum_i p_i
                                  \le O(nL).                        \tag{12}
$$
In particular $\Delta_i$ refers to the full log sum, **not** the count with the maximality filter.

For completeness, tensorization of entropy for product spaces gives for real $|\xi|\le1/(C L)$
$$
 {\rm Ent}(e^{\xi F})
 \le \mathbb E e^{\xi F}\sum_i(e^{-\xi\Delta_i}-1+\xi\Delta_i)
 \le C_1 n L\,\xi^2\mathbb E e^{\xi F}.
$$
The middle notation means expectation of the product. The first inequality follows by using $e^{\xi(F-\Delta_i)}$, which does not use index $i$, as the comparison constant in each conditional entropy. Integrating the resulting derivative bound for $\xi^{-1}\log\mathbb E e^{\xi F}$ gives
$$
 \Pr(|F-\mathbb EF|>x)\le
                    2\exp[-c_1\min(x^2/(nL),x/L)].                \tag{13}
$$
On the other hand (7) and Paley–Zygmund show that $F\ge B-O(n^{1-\phi+\eta/4})$ with probability at least $\exp(-n^{1-2\phi+o(1)})$. Comparing with (13) gives $\mathbb E F\ge B-\tfrac12 n^{1-\phi+\eta}$ eventually; a second application of (13) proves (5). The subsequence used to select the filter did not affect the final inequality, so the conclusion holds on the full indicated range by the subsequence principle.

The accuracy $n^{1-\phi+\eta}$ is not the claimed fluctuation scale. It is the one-sided loss allowed when comparing **two partly shared environments**, where a separate penalty will pay for it.

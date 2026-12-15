# Zigzag IV. From the matching window to the full sequence

**Historical interface version.** See the [unified theorem and proof map](../README.md). The external comparisons of §1 below are now replaced by [VIII](LOWER-COMPARISON.md), [X](HIGH-SINGLE.md) and [XI](HIGH-EXCHANGE.md). Sections 2–4 still supply weight, cutoff and median-inversion arguments used there. We use $G_n=G(n,1/2)$ and the following definitions from [Heckel–Riordan (2), (8), (14)](https://arxiv.org/pdf/2103.14014#page=8):
$$
 \begin{gathered}
 L=\log n,\quad A=2/\log2,\quad
 \alpha_0=2\log_2 n-2\log_2\log_2 n+2\log_2(e/2)+1,\\
 a=\lfloor\alpha_0\rfloor,\quad b=a-1,\quad
 \phi=\alpha_0-a,\quad \mu_i=\binom ni 2^{-\binom i2},\\
 \theta=(\log\mu_a)/L=\phi+o(1),\qquad
                         \lambda=\max(\theta,1-\theta)/2 .
 \end{gathered}
$$
All unmarked logarithms are natural.

**Conclusion using the comparisons in §1.** There are deterministic intervals of length $n^{\lambda+o(1)}$ containing $\chi(G_n)$ with probability tending to one. For every fixed $\epsilon>0$,
$$
        \sup_x\Pr\{\chi(G_n)\in[x,x+n^{\lambda-\epsilon}]\}
                                      \longrightarrow0 .            \tag{1}
$$
These are the two assertions of the [Zigzag Conjecture, Conjecture 10](https://doi.org/10.1112/jlms.12794), on the **whole sequence**. This is not an assertion of a full-sequence central limit theorem, an asymptotic variance formula, or an extension to other edge probabilities.

The new probabilistic work is [I](MATCHING-COUNTS.md), [II](SHARED-ENVIRONMENTS.md), [III](INCOMPATIBLE-INSERTIONS.md) and the lower-phase application below. In particular III (5) is proved directly for the true graph label process. The comparison of chromatic number to such a log-sum root is not implicit in that statement.

## 1. Imported results and how much is needed

We use [Howe, Huffman, Kohlmeyer and Kruer, *Anti-concentration of the chromatic number of a dense random graph*, v1](https://hexagonmath.org/pdf/2611.00582v1), abbreviated HHKK. Their **headline** Theorem 1.1 alone, which gives anti-concentration below $n^{1/4}$, would not suffice. To make the dependency precise, these are the intermediate results used, with no assumption of a matching-window theorem in an open phase:

* When $\phi\to0$ or $\phi\to1$, use the endpoint shift of Lemma 2.1 with the corresponding choice of label size, and the endpoint comparison in §3. These give vanishing interval mass at width $n^{1/2-\epsilon}$ for every fixed $\epsilon>0$. As in their §6 take label size $a-1$ at limit zero and $a$ at limit one.
* In compact phase intervals inside $(1/2,1)$ use (4.1) and its normal-limit conclusion. On compact intervals inside $(1/3,2/3)$ use (5.1) and its two-count normal-limit conclusion. We specify the scales in §5.
* If $\phi\to\varphi\in(0,1/3)$ use the first paragraph of §3 and its proof, on a compact lower interval containing the sequence eventually. Write $K_{\rm mat}$ for the zero in their bracket of the real-graph log sum (1.3) using just label size $b$ with cap $c=b-1$ on the remaining classes. With probability tending to one,
$$
    |\chi(G_n)-K_{\rm mat}|\le n^{\gamma_H(\phi)},\qquad
    \gamma_H(\phi)=\tfrac12(\max(\phi,.15)+\sigma(\phi)),
    \quad\sigma(\phi)=
      \begin{cases}.38&\phi\le .15,\\(1-\phi)/2&\phi>.15.\end{cases}   \tag{2}
$$
  In particular this exponent stays strictly below $\gamma=(1-\varphi)/2$, even when the limit is $.15$.
* For $\phi\to1/3$ use that same §3 comparison for $K_{\rm mix}$, now with label sizes $b,a$ simultaneously, still with cap $b-1$. In this case the error is at most $n^{1/4}$ with probability tending to one, strictly below $n^\gamma$.

This list refers to the specific [November 2026 preprint](https://hexagonmath.org/2611.00582v1), including estimates stated within its proof, not an independent reproduction of the cap-colouring second moments. The rest of this note verifies the interface, including the summation cutoff; the dependence of the chromatic conclusion on these inputs should be kept explicit. In the last two cases we need neither the HHKK anti-concentration for the matching roots nor any independent-set count limit theorem.

## 2. Weight checks

For the remainder of §§2–4 take $\phi\to\varphi\in(0,1/3]$. To write out the HHKK weights let
$$
 d_i=i!\,2^{\binom i2},\quad
 Z_c(y)=\sum_{i=1}^c e^{iy}/d_i,\quad
 L_0(x,j,c)=x\log x-x-j\log j+j+
                             j\log Z_c(y)-xy,
$$
where $(\log Z_c)'(y)=x/j$ and $e^{iy}$ means the exponential with integer index $i$, not an imaginary argument. For a matching of $s$ size-$b$ and $t$ size-$a$ labels use
$$
         x=n-bs-at,\quad j=K-s-t,\quad
                  \ell_K(s,t)=L_0(x,j,b-1).                         \tag{3}
$$
The empty-match root has $n/K=\alpha_0-1-A+o(1)$, and the bracket in HHKK §§1–2 differs in $K$ by $O(n/a^3)$ from that root. In particular we can work on the wider deterministic interval
$$
             |n/K-(\alpha_0-1-A)|\le\zeta_n,\qquad\zeta_n=o(1),     \tag{4}
$$
taking $\zeta_n$ slowly enough that the imported root belongs to its middle half with probability tending to one, with room for $n^{.6}$ shifts. We can also take $\zeta_n\ge1/\sqrt L$.

Uniformly for $bs\le .24 n,\ t\le\sqrt n$ and $K$ in (4), $x\asymp n$, $j\asymp n/b$, and
$$
              c-x/j=\frac{A-1-\phi+o(1)}{1-bs/n}
                           +\frac{bs/n}{1-bs/n}
$$
is bounded above and bounded away from zero. The tilted class-size law $\pi_i=e^{iy}/(d_i Z_c(y))$ therefore has a bounded centered tilt: $y=\log c+c\log 2+O(1)$. Indeed consecutive weights downward from the top have ratio $i2^{i-1}e^{-y}$, giving geometric or faster tails at each fixed centered tilt, with limiting mean gap ranging from zero to infinity monotonically as the centered tilt decreases. In particular $\pi_c\asymp1$, and the same order holds for the extrapolated ratio $e^{uy}/(d_u Z_c(y))$ for $u=b,a$.

Differentiating at the optimizing $y$ gives
$$
           \partial_K\ell_K=\log Z_c(y)-\log j=(1+o(1))aL,
                    \qquad\partial_x L_0=\log x-y .
$$
For insertion of a size-$u$ class, exponentiating the directional derivative gives $j e^{uy}/(x^u Z_c(y))$. The actual finite-step weight ratio is comparable to
$$
             \frac{j}{\mu_u(x)}\,\frac{e^{uy}}{d_u Z_c(y)},
        \qquad \mu_u(x)=(x)_u/d_u ,                                 \tag{5}
$$
by integrating over a unit step: all the uniform order bounds persist, and $(x)_u/x^u=1+o(1)$. For $u=b$ this is precisely III (3), since $\mu_b(x)/\mu_b=(x)_b/(n)_b$. For $u=a$ its logarithm is $O(L)$. The derivative bound also holds for the log sum over any fixed nonempty list of matchings in these ranges, by averaging.

## 3. Removing the cutoff without a window loss

Let $F_K$ be the log sum with the III caps $s\le S=\lfloor .05 n/b\rfloor$ and $t\le R=\lfloor\sqrt n\rfloor$ in the mixed case, or $t=0$ otherwise. We prove that with probability tending to one the full HHKK log sum exceeds $F_K$ by $o(1)$, uniformly on (4).

First, the actual number of size-$a$ labels is at most $\sqrt n$ with probability tending to one by Markov. In the graph, the first moment of the size-$b$ matching count is exactly
$$
          \mathbb E M_s^{\rm graph}=\mu_b^s P_s/s!,
$$
by independence of edges inside disjoint sets. Its log has the same expansion (1) of I. Since $g(w)\ge w^2/2$, at $w=.24$ the exponent is strictly negative, so no matching reaches this fraction with probability tending to one. The same argument at $.05$ already proves the cutoff when $\varphi\le.07$ since $.07/A<.05/2$.

Take $\varphi>.07$. Set $L_b=L_0(n,K,b)$ and let $\pi^*$ be its tilted size law. Uniformly on (4) we have
$$
               \pi_b^*\asymp 1,\qquad \pi_b^*\le 1/26+o(1).          \tag{6}
$$
Here the order estimate is by bounded centered tilt; the upper bound follows from the HHKK §2 comparison, which we detail. In the gap variable $r=a-i\ge1$, any limiting law is proportional to $2^{-(r-\xi)^2/2}$ for some bounded center $\xi$ by the ratio argument in §2. Its mean is $1+A-\varphi\ge1+A-1/3$. At center $3.5$ the first six masses are proportional to $8,32,64,64,32,8$ of sum $208$, symmetric about $3.5$. The additional weighted first moment about $3.5$ is less than $4$ in these units: the next mass is $1$, then $1/16$, then successive ratios at most $1/32$. Thus the required mean is strictly larger, so the center is higher and the mass at gap one at most $8/208$.

The annealed log weight at $s$ satisfies the useful exact-to-logarithmic identity
$$
 \log\mathbb E M_s^{\rm graph}+\ell_K(s,0)
           = L_b-K D(\nu\Vert\pi^*)+O(L),                         \tag{7}
$$
where $\nu_b=s/K$, and on the other sizes $\nu$ is $1-s/K$ times the residual tilt from (3). To see this, expand the matching count as $n!/[(n-bs)!s!d_b^s]$ and use Stirling on these three factorials. The resulting expression is $n\log n-n-K\log K+K+K H(\nu)-K\sum_i\nu_i\log d_i+O(L)$; the mean constraint on $\nu$ gives (7). This works for real $K$.

When $s>S$ and $bs\le .24n$, (6) and binary projection of the divergence in (7) give a loss $\Omega(n/b)$. Consequently with high probability the **total** weight at these $s$ has log at most $L_b-c n/b$ for a fixed $c>0$, at any deterministic $K$ in (4), by Markov. Adding the size-$a$ labels on the earlier count event increases this log by only $O(\sqrt n L)$, since removal of those labels preserves $s$ and each insertion costs $O(L)$ on the log scale.

For a lower bound on the truncated sum take $s_1$ nearest $K\pi_b^*$. In (7) its divergence term $K D$ is $o(1)$: the mass on $b$ changes by $O(1/K)$, and the mean of the residual changes by $O(b/K)$ from that of $\pi^*$ conditional on size below $b$. The residual tilt has variance bounded above and below by positive constants throughout this short interpolation, so its tilt change is $O(b/K)$ and divergence $O((b/K)^2)$ by the second derivative of its log partition. Also $bs_1/n\le1/26+o(1)$ and is bounded away from zero. Since $A g(1/26)/(1/26)<.07$, $s_1$ is strictly inside the annealed feasible range of I. For iid counts $T=\mu_b+O(L\sqrt{\mu_b})$ the difference of the two log count expectations is
$$
       \log\big((T)_{s_1}/\mu_b^{s_1}\big)
                 =O(s_1^2/\mu_b+s_1 L/\sqrt{\mu_b})=o(n/b).
$$
By I (5) the iid truncated log sum is at least $L_b-o(n/b)$ with high probability. The same holds with independent indicators by the count conditioning in III, and on the actual graph by the smooth comparison III (4), using for instance a transition band $n^{.6}=o(n/b)$. We can use just size $b$ for this lower bound.

To justify uniformity, take a deterministic grid on (4) of mesh at most $n/L^5$ and cardinality $O(L^5)$. The failure probabilities above on that grid are summable by a union bound: the count and first-moment tails are superpolynomial, I (5) has exponential saving in a positive power, and the comparison costs $O(n^{-.30+o(1)})$ per point. For the size-$a$ count event only a single global Markov bound is needed. Between adjacent points all relevant logs move by $O(n/L^3)=o(n/b)$ by the slope bound. Empty sums on the large-size side simply contribute nothing. This proves the asserted cutoff with an exponentially small ratio.

## 4. Inverting the random log

Write $K_\circ$ for the appropriate imported root. At every deterministic $K$ in (4), III (5) applies to $F_K$ with $\gamma=(1-\varphi)/2$. This assertion is uniform over such $K$ in the sequential sense: all estimates hold if one chooses any deterministic sequence in the bracket. The deterministic centers may vary with $K$.

Let $k_n$ be a median of $K_\circ$, which is eventually inside the bracket. On the event of §3 and root location, both of probability tending to one, $|F_{K_\circ}|=o(1)$ and the truncated log has slope $(1+o(1))aL$. Thus with probability at least $1/2-o(1)$, $F_{k_n}$ is at most $1$, and with probability at least $1/2-o(1)$ it is at least $-1$. Its concentration about a deterministic center at scale $n^{\gamma+\epsilon/2}$ forces that center to have magnitude at most $1+n^{\gamma+\epsilon/2}$. Hence for every small fixed $\epsilon>0$,
$$
                  \Pr(|K_\circ-k_n|>n^{\gamma+\epsilon})\to0.
$$
For an arbitrary deterministic interval of length $n^{\gamma-\epsilon}$ intersecting the bracket, take any deterministic point $K$ in that intersection. A root in the interval then implies $|F_K|\le1+O(aL)n^{\gamma-\epsilon}$ on the same high-probability event. The second part of III (5) at exponent $\gamma-\epsilon/2$ makes this probability $o(1)$. Intervals outside the bracket have negligible mass as well. Transferring from the root to $\chi(G_n)$ by §1 costs strictly less than $n^{\gamma-\epsilon}$ for all sufficiently small $\epsilon$, which suffices by monotonicity. This proves the desired two exponents when $0<\varphi\le1/3$.

## 5. The other phases and the quantifiers

For $1/3<\varphi\le1/2$ the scales $w_a,w_b$ in HHKK (5.1) have exponents $\varphi/2$ and $(1-\varphi)/2$ respectively. Indeed $w_a=(1-\phi)\sqrt{\mu_a}/a$ and $w_b$ is the top-class count of order $n/a$, divided by $\sqrt{\mu_b}$ and by a derivative of order $aL$. Their Euclidean norm has the desired exponent, also at $\varphi=1/2$. The centered and scaled variable converges to a standard normal by their two-count comparison. For $1/2<\varphi<1$, HHKK (4.1) instead has the single scale $(1-\phi)\sqrt{\mu_a}/a$ of exponent $\varphi/2$ and a normal limit. Tightness and continuity of those limiting distributions give the upper and lower window assertions, respectively. At $\varphi=0,1$ the upper bound follows by revealing independent vertex edge-batches: changing just the edges incident to one vertex changes the chromatic number by at most one by deletion and re-extension. The lower side is the HHKK endpoint result specified in §1.

Finally on **every** subsequence one can pass to a further subsequence with $\phi\to\varphi\in[0,1]$. There $\lambda\to\max(\varphi,1-\varphi)/2$. The just-proved bounds with a smaller fixed slack give (1) by contradiction. For the upper side center at a median of the chromatic number itself, since a deterministic interval with mass above one half contains every median. Thus for every fixed $\epsilon>0$ the interval of radius $n^{\lambda+\epsilon}$ at this median has mass tending to one on the full sequence. A slow diagonal choice $\epsilon\downarrow0$ proves the claimed $o(1)$ exponent. The two sides do not require the same choice of a deterministic center.

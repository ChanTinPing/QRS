# Zigzag II. The shared-environment cutoff for the log matching sum

Use the indexed iid label model, $S,W,A,T,\phi,L$, and the weight condition [I (4)](MATCHING-COUNTS.md). In particular $0<\phi<\min(A,1/2)$. Write $F$ for the log sum over all matchings of size at most $S$. We show
$$
                          \operatorname{Var}(F)\le n^{1-\phi+o(1)}. \tag{1}
$$
The one-sided annealed comparison of I used the weaker scale $n^{1-\phi+o(1)}$ **on the log itself**. Here the standard deviation will be at most its square root.

## 1. An integrated comparison

Use two copies of $T-1$ indexed labels. Independently at each position, the second environment uses the first label with probability $r$ and an independent draw otherwise. For an independent uniform $b$-set $e$, let $\Delta(e),\widetilde\Delta(e)$ be the increments of $F$ on inserting **the same** new label in the two environments. Then
$$
 \operatorname{Var}(F)
   = T\int_0^1\mathbb E[\operatorname{Cov}_e(\Delta(e),\widetilde\Delta(e))]\,dr
   \ \le T\int_0^1\mathbb E[\Delta(e)\widetilde\Delta(e)]\,dr .       \tag{2}
$$
Indeed, on the original $T$ coordinates interpolate the expectation of the product of the two log sums. Differentiation of the multilinear expectation switches one coordinate from independent to shared, with the remaining $T-1$ coupled as stated. The difference is the conditional covariance, unaffected by subtracting both pre-insertion logs. The endpoint expectations differ by the variance. Nonnegative increments give the inequality.

For a fixed environment, denote weighted matching expectation by $\langle\cdot\rangle$ and let $V_I$ be the uncovered vertex set of matching $I$, $s=|I|$. Exactly,
$$
 e^{\Delta(e)}-1=\left\langle
 \mathbf1_{\{s<S\}}e^{\ell_{s+1}-\ell_s}
                            \mathbf1_{\{e\subset V_I\}}\right\rangle .
$$
Consequently $\mathbb E_e\Delta(e)\le C n/(bT)$ and $0\le\Delta(e)\le C L$. Fix any sufficiently small $\epsilon>0$. The part of (2) with $1-r<n^{-\phi+\epsilon}$ costs at most $n^{1-\phi+\epsilon+o(1)}$. For the rest it suffices, using I (4) and $\log(1+x)\le x$, to prove
$$
 \mathbb E\left\langle
   \frac{(|V_I\cap V_{I'}|)_b}{(n)_b\,q_s q_t}
           \right\rangle_{1,2}\le n^{o(1)}
       \quad\text{uniformly for }1-r\ge n^{-\phi+\epsilon}.         \tag{3}
$$
Here the matching pair is independently sampled **conditional on the two environments**, with $t=|I'|$. The fraction is always polynomially bounded since $s,t\le S$.

## 2. Annealed pair ledger

Use $T-1$ in $f,B,s_0$ in what follows. Write $D=1-r$, choose $0<\eta<\epsilon/4$, and let $s_+=s_0+\lceil L\rceil$. With probability $1-n^{-\omega(1)}$ both environments have log sums at least $B-n^{1-\phi+\eta}$ by I (5), and neither contains any matching of size above $s_+$, **even if outside the summation cap**. The latter follows from (2)–(3) of I by first moment at $s_++1$. Denote this event by $\mathcal G$. In the sizes remaining,
$$
                f(s)+\ell_s\le B+O(L^2)                         \tag{4}
$$
by I (6). Restricting the numerator of the expectation to $\mathcal G$, and then lower bounding its two denominators, therefore costs at most
$$
                         \exp\{2n^{1-\phi+\eta}+O(L^2)\}             \tag{5}
$$
relative to the product of the **annealed** size-$s$ and size-$t$ matching counts. We can sum the estimates over all $O(n^2)$ size pairs. We will use (5) only for exceptional contributions, not for the ordinary term.

Choose independent index subsets of sizes $s,t$ and let $j$ be the number of indices used by both and in the shared state. This refers to the Bernoulli coupling, not accidental equality of two independent sets of vertices. Conditional on the indices and sharing indicators, the probability of both matchings is $P_s P_t/P_j$. Thus the relative pair count at $j$ is bounded by
$$
              U_j=r^j \binom sj\binom tj e^{-f(j)} .                 \tag{6}
$$
Indeed nominate the $j$ shared indices, average their number of choices, and use $\binom sj\binom tj/\binom{T-1}j$. Conditional on the two matchings and this pattern of indices and indicators, the shared vertices form a uniform disjoint tuple, and the exclusive arms are independent uniform disjoint tuples outside them.

For $j\le n/L^2$, the uncovered intersection divided by $n$ is
$$
       (1-bs/n)(1-bt/n)+O(1/\sqrt L)
$$
except with conditional probability $\exp(-\Omega(n/L))$. This follows as in I §2.1, using that the mean fraction is $(1-bs/n)(1-bt/n)/(1-bj/n)$. On the displayed range of intersection sizes, the fraction in (3) is $\exp(O(b/\sqrt L+b^2/n))=n^{o(1)}$, directly under the normalized Gibbs laws. For the exceptional range observe that $\sum_{j\le n/L^2}U_j\le\exp(n^{1-\phi+o(1)}+O(1))$. For example, $\log(1/P_j)=O(j)$ there and $\binom sj\binom tj/\binom{T-1}j\le (C S^2/(jT))^j$ for $j>0$. Thus the exceptional probability absorbs (5), (6) and every polynomial factor.

For $j>n/L^2$ with $bj/n$ bounded below $w_*$ by a fixed margin, (6) is $\exp(-\Omega(jL))$ as in I §2.2: use $(C S^2/(jT))^j$ and $-\log P_j\le ng(bj/n)+O(L)$. This absorbs (5) too.

## 3. The near-coincidence bill

It remains to handle $bj/n$ close to $w_*$. By I (2)–(3) there is a fixed $\kappa>0$ such that on a sufficiently small neighborhood, with $u=s_+-j$,
$$
                    f(j)\ge(\phi+\kappa)u L-O(L^2).                \tag{7}
$$
Indeed the slope toward smaller $j$ exceeds $(\phi+\kappa)L$, and $f(s_+)\ge-O(L^2)$. We have $j\ge c n/L$. Put $l=s-j$ and $h=t-j$, both at most $u$.

A crude use of (6) could lose **two** binomial entropies of order $u\log(n/u)$, but (7) can pay just over **one** at the relevant scale. We use that neither environment has a larger matching. In the second arm, each of its $h$ exclusive indices in the shared state whose label misses all the first arm's $bl$ exclusive vertices can be added to the first matching. Indeed it also avoids the common vertices, and its index cannot be in the first matching since it is shared but not common. All such indices can be added simultaneously. Thus at least
$$
                           m=(l+h-u)_+
$$
of its exclusive indices must either be in the nonshared state or hit the $bl$ vertices.

Accordingly, when bounding the contribution **on** $\mathcal G$, (6) can be multiplied by the additional upper bound
$$
                       2^h(D+C b^2 l/n)^m.                        \tag{8}
$$
To verify this, fix both index sets and nominate the exact $j$ shared common positions. They cost $r^j$. Any other common index must be nonshared. For each pattern of sharing indicators satisfying these requirements, the probability of two matchings is the same $P_s P_t/P_j$ and the stated conditional law of the two arms is the same. For a specified list of $a$ exclusive positions required to hit the $bl$ vertices, the conditional probability is at most $(C b^2 l/n)^a$, by sequential exposure of the second tuple in a domain always of size at least $(1-W)n$. For each of the other designated failures one may charge $D$ for its independent nonshared mark. Summing these alternatives and the choices of the $m$ positions proves (8); unnecessary nonsharing requirements may be dropped in this upper bound. No independence of the two **weighted** matchings before conditioning on environments is claimed.

If $0\le u\le Dn/L^4$, use (6) without (8). The cost $r^j\le\exp(-c D n/L)$ dominates both binomials (log at most $2u\log(en)$), the $O(L^2)$ from (7), and (5). If $u>Dn/L^4$, then
$$
 \begin{aligned}
 \log\!\left[\binom sj\binom tj\right]&\le(l+h)\log(n/u)+O(u),\\
 \log[2^h(D+C b^2 l/n)^m]&\le -m\log(n/u)+O(u\log L).
 \end{aligned}
$$
For the first, $l\log(u/l),h\log(u/h)\le u/e$. As $l+h-m\le u$ and $\log(n/u)\le(\phi-\epsilon)L+4\log L$, (7) leaves the upper bound $\exp(-\Omega(u L)+O(L^2))$ on the product of (6) and (8). This again absorbs (5).

All estimates are uniform in the stated coupling range, and $\mathcal G^c$ has negligible contribution even against the polynomial worst-case readout. This proves (3). Using it in (2) gives $T\,n^{-2\phi+o(1)}$ off the narrow region of width $n^{-\phi+\epsilon}$. Sending $\epsilon$ down proves (1).

## 4. The count-randomized model: both sides

Let $M\sim\operatorname{Bin}(N,p)$, $\bar T=Np=n^{1+\phi+o(1)}$, $p=o(1)$, independent of an iid sequence of labels. Write $F_M$ for the log sum on its first $M$ indices, with weights fixed in advance satisfying I (4) with $T=\bar T$. For **every** $\epsilon>0$ and $\gamma=(1-\phi)/2$,
$$
 \begin{aligned}
  \Pr(|F_M-\mathbb E F_{\lfloor\bar T\rfloor}|>n^{\gamma+\epsilon})&\to0,\\
        \sup_x\Pr(F_M\in[x,x+n^{\gamma-\epsilon}])&\to0 .           \tag{9}
 \end{aligned}
$$
For the first line restrict to $|M-\bar T|\le L\sqrt{\bar T}$. The bound (1) is uniform there; on adding one label the expected change is at most $C n/(b\bar T)$ by §1, so the centers change in total by at most $n^{\gamma+o(1)}$. Apply Chebyshev.

For the second line couple $M$ to $M'=(M-h)_+$ with $h=\lfloor\sqrt{\bar T}/L\rfloor$. Their laws have total variation $o(1)$ by unimodality and the $O(1/\sqrt{\bar T})$ maximum atom bound for the binomial. Starting at the original random list, delete $h$ indices successively and uniformly without replacement, or stop at zero. The terminal log sum has law $F_{M'}$ because the surviving labels are still iid conditional on the count.

On the above count window each visited list has, with probability $1-o(1)$ simultaneously, Gibbs mean size at least $c n/(2b)$ by I and a union bound. At each step before a first failure the log drop lies in $[0,C L]$ and has conditional expectation at least $c' n/(b\bar T)$: the removal loss is at least the inclusion probability, whose average is the Gibbs mean size divided by the list length. The conditional statement uses only observed labels and fresh randomness in choosing the deletion, **not** the future success of any estimate. To see the lower-tail claim explicitly, replace post-failure drops by the drift lower bound and normalize by $C L$. For a normalized drop $X\in[0,1]$, $e^{-X}\le1-(1-e^{-1})X$. Iterating this conditional inequality and using exponential Markov shows that the sum is at least a fixed positive fraction of the sum of drift bounds except with probability $\exp(-\Omega(hn/(b\bar T L)))$. This tends to zero, and $hn/(b\bar T)=n^{\gamma+o(1)}$. Thus $F_M-F_{M'}>n^{\gamma-\epsilon}$ with probability tending to one. Comparing distribution functions of these two variables whose laws are $o(1)$ apart in total variation proves the second line, including possible atoms by using a left limit.

In particular, the anti-concentration argument uses **deletion from the observed family**, not a lower bound on the average logarithm of a new insertion by the logarithm of its average. The latter could fail when most fresh labels do not extend a typical large matching.

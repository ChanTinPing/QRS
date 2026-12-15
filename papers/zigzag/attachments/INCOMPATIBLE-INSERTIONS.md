# Zigzag III. Transferring matching readouts from iid labels to a dense graph

The dependence between large independent sets of a graph is not negligible in total variation. We price **pairs of incompatible insertions**, not the number of labels changed times a worst single-label bound. This matters at the transition. We use only a smooth scalar observable; the log sum itself need not be approximated on a common probability space.

## 1. A comparison lemma

For the graph model used here, [independent replacement by planting](PLANTING.md) gives a shorter proof with the covariance in place of the sum of two probabilities and only one charge per unordered pair. The proof below also works without a monotone planting.

Let $I_e$ be finitely many Bernoulli variables with means $p_e$, indexed by labels. Write $e\sim f$ for distinct neighbors in a dependency graph: $I_e$ is independent of the joint vector outside $e$ and its neighborhood. Let $J_e$ be the fully independent model with these marginals. Let $F$ be the log of a weighted sum over feasible subsets of the available labels. The subset weights are fixed nonnegative numbers independent of availability and the empty subset has positive weight. Suppose neighbors cannot occur together in a feasible subset. Assume the log increments on inserting $e$ in any background lie in $[0,D_e]$.

For any twice continuously differentiable $\psi$ with bounded first and second derivatives,
$$
 \left|\mathbb E\psi(F(I))-\mathbb E\psi(F(J))\right|
 \le(\|\psi'\|_\infty+\|\psi''\|_\infty)
       \sum_e\sum_{f\sim e}
             D_eD_f\,[\Pr(I_e I_f=1)+p_ep_f].                      \tag{1}
$$
To prove this, fix a background with neither $e$ nor $f$. Their increments in the **sum**, relative to its initial value, are $x,y\ge0$. Incompatibility gives $1+x+y$ after inserting both. The four log values, less the original, are $0,a,b,\log(1+x+y)$ with $a=\log(1+x), b=\log(1+y)$. The deficit of the last from $a+b$ is
$$
        a-\log(1+x e^{-b})\le b(1-e^{-a})\le ab.
$$
Adding and subtracting the value of the readout at the original log plus $a+b$ bounds its mixed difference by $(\|\psi'\|_\infty+\|\psi''\|_\infty)D_eD_f$.

At each index independently select the real indicator with probability $r$ and the iid indicator otherwise; take the two vectors independent. Differentiate the multilinear average over the selection. Each derivative term is the expectation of $(I_e-p_e)$ times the first difference of $\psi(F)$ at $e$ on the other mixed indicators. Conditional on the selector pattern, remove only **real-selected** neighbors of $e$ by setting their indicators to zero in that difference. The remaining vector is independent of $I_e$, including the still-present iid neighbors, so the resulting expectation vanishes. Restore each present real neighbor and use the mixed bound and $\mathbb E[|I_e-p_e|I_f]\le \Pr(I_eI_f=1)+p_ep_f$. Integrating from 0 to 1 proves (1).

## 2. The relevant labels and their prices

Take the notation of the [target](../README.md), and now work on any sequence with $\phi(n)\to\varphi\in(0,1/3]$. In the remainder of this note exponents use the **limit** $\varphi$. The labels are all vertex sets of size $b$, optionally also of size $a=b+1$. A real label is available if independent in $G(n,1/2)$, so
$$
 p_i=2^{-\binom i2},\qquad
 \mu_b=\binom n b p_b=n^{1+\varphi+o(1)},\qquad
 \mu_a=\binom n a p_a=n^{\varphi+o(1)} .
$$
A label is adjacent in the dependency graph to every other label meeting it in at least two vertices. Indeed their edge indicators in the underlying graph are the possible shared variables. All such neighbors are incompatible in a matching.

For $i,j\in\{b,a\}$ the sums of joint presence probabilities over ordered neighboring pairs of sizes $i,j$ are bounded respectively by
$$
              n^{2\varphi+o(1)},\quad n^{\varphi+o(1)},\quad
             n^{o(1)}
              \qquad\text{for }bb,\ ab\text{ or }ba,\ aa.           \tag{2}
$$
The products of means are no larger. Here are details including near-containment. On exposing a fixed independent $i$-set, the conditional expected number of $j$-sets meeting it in exactly $h$ points is
$$
        R_h=\binom ih\binom{n-i}{j-h}p_j\,2^{\binom h2}.
$$
Use $2\le h\le H$, with $H=\min(i,j)$ when $i\ne j$ and $H=i-1$ otherwise. For $h=2$ this is at most $\mu_j n^{-2+o(1)}$. For equal sizes $R_H\le n^{-1+o(1)}$ since $2^b=n^{2+o(1)}$. For $(i,j)=(a,b)$ it is $a$, and for $(b,a)$ it is $(n-b)2^{-b}$. The maximum is at one of the two endpoints for large $n$: the consecutive ratio is
$$
             2^h(i-h)(j-h)/[(h+1)(n-i-j+h+1)] .
$$
It is below one for $h\le0.4b$ and above one for $0.6b\le h<H$; in the intervening range it is increasing since the ratio of two consecutive ratios tends uniformly to 2. Multiplying by $\mu_i$ and the logarithmic number of terms proves (2).

Use weights $e^{\ell(s,t)}$ where $s,t$ count size-$b$, size-$a$ matched labels. Impose the fixed caps
$$
          0\le s\le S=\lfloor .05 n/b\rfloor,\qquad
          0\le t\le R=\lfloor\sqrt n\rfloor
$$
(or $R=0$ for the single-size sum). Write $x=n-bs-at$. Assume for $s<S$ the uniform condition
$$
             e^{\ell(s+1,t)-\ell(s,t)}
                  \frac{(x)_b}{(n)_b}\asymp n/(b\mu_b),            \tag{3}
$$
and if $R>0$ assume $\ell(s,t+1)-\ell(s,t)\le O(\log n)$ on the corresponding domain. In particular (3) restricts the size-$b$ response even if size-$a$ labels have already been selected. By deletion an inserted label contributes at most the largest weight ratio to the pre-insertion sum in relative units. Since
$$
            (x)_b/(n)_b\ge n^{A\log(.95)+o(1)},\qquad
                         -A\log(.95)<.15,
$$
we can use
$$
               D_b\le n^{-(\varphi-.15)_++o(1)},\qquad D_a\le O(\log n).
$$
Equations (1)–(2) now give
$$
 \boxed{\quad
 |\mathbb E\psi(F(I))-\mathbb E\psi(F(J))|
       \le(\|\psi'\|_\infty+\|\psi''\|_\infty)n^{.30+o(1)}.
       \quad}                                                       \tag{4}
$$
For example the $bb$ exponent is $2\varphi-2(\varphi-.15)_+$ and the $ab$ exponent at most $.15$. This is below $(1-\varphi)/2$ on the entire range, including the transition $\varphi=1/3$.

## 3. Both window bounds in the real graph

Set $\gamma=(1-\varphi)/2$. Under the assumptions of §2 there is a deterministic center $c_n$ such that, for every fixed $\epsilon>0$,
$$
 \begin{aligned}
     \Pr(|F(I)-c_n|>n^{\gamma+\epsilon})&\longrightarrow0,\\
      \sup_z\Pr(F(I)\in[z,z+n^{\gamma-\epsilon}])&\longrightarrow0.
 \end{aligned}                                                       \tag{5}
$$
The statements hold along arbitrary deterministic choices of the weights satisfying the hypotheses with uniform constants.

First use fully independent indicators $J$. The two counts of labels are independent binomials. Conditional on the counts their locations are uniform without replacement in each size, independently between sizes. They may be replaced with iid indexed labels with $o(1)$ total variation error on the resulting readout, by the birthday bound and $\binom n i=n^{\omega(1)}$ for $i=a,b$. In the single-size setting (5) for this model is exactly [II (9)](SHARED-ENVIRONMENTS.md) with $\phi$ there equal to $\varphi$ here and $\ell_s=\ell(s,0)$.

In the mixed case the number of size-$a$ labels is at most $n^{\varphi+o(1)}$ with probability tending to one, for example by a factor $\log n$ above its mean. Thus including them increases the log by at most $n^{\varphi+o(1)}\le n^{\gamma+o(1)}$, adequate for the upper window with the same center. For the lower window use the deletion proof in II §4 on the size-$b$ indices while leaving the size-$a$ list intact. The small-size assertion needed there remains true. Indeed the total weight with $s<c n/b$ increases from its single-size value by at most a factor $\exp(n^{\varphi+o(1)})$ on the indicated count event, since deleting a size-$a$ label does not change $s$. The denominator can only increase, so I's $\exp(-c n/b)$ small-size probability bound still gives exponential decay. This applies along the entire deletion sequence by the same union bound. The increment bound $O(\log n)$ at deletion is valid by (3) and the minimum $x$ bound. The binomial count shift has the same total variation cost as before by independence. This proves both conclusions for $J$.

Finally one can take $\epsilon>0$ arbitrarily small with $\gamma-\epsilon>.30$, since larger $\epsilon$ in (5) only weakens both assertions. Majorize an interval indicator by a $C^2$ cutoff supported on the interval enlarged by $n^{\gamma-\epsilon}$ at both ends, with derivatives bounded by $O(n^{-\gamma+\epsilon})$ and $O(n^{-2\gamma+2\epsilon})$. Equation (4) gives an $o(1)$ transfer error; apply the iid interval estimate with $\epsilon/2$. The same smooth majorization for the complement of the upper window, leaving the half-size inner window untouched, proves the first line of (5). No approximate independence assertion for the entire unweighted label vector has been used.

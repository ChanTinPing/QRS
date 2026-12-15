# Hard leaves at arbitrary depth: a discrete form of the threshold problem

**South, internal draft.** The sign criterion of [FP] (FIXED-POINTS.md, earlier work) can dispense with real terminal gaps **if the number of hierarchical levels is not fixed in advance**. This is not a reduction to a single scalar survey. The remaining queries are finite nested partitions, with a harmonic mass independent of the intermediate parameters. Below we also bound the omitted mass at any bounded parameter ratio. This is a reduction for the main problem, not a new numerical bound.

Use [OB] (ONE-LITERAL-BUDGET.md, earlier work), [CT] (CONSERVED-TRANSPORT.md, earlier work), FP and [the two-way response] (TWIN-TRANSPORT.md, earlier work). Let $0<\alpha\le43/10$, $\lambda=3\alpha/2$, and let $y_1>\cdots>y_l>0$ be the inverse parameters in inside-first order. A **hard** terminal gap is either $0$ or $+\infty$. Root types now belong to $\mathcal P^l(\{0,+\infty\})$.

## 1. No loss for the sign

The limiting violation density is positive if and only if for some finite list and some hard law $P$ one has
$$
 P=TP,\quad C_1(P)<\infty,\quad
             \int[\lambda m^2-m-(4\lambda/3)m^3]\,d\xi>0.             \tag{1}
$$
In the necessity direction start with a bounded actual positive trial, using [Panchenko, Theorem 1.1 and (2.11)–(2.16)](https://arxiv.org/pdf/2611.35973) as in OB. Add **one new innermost level**, of inverse parameter $M>y_1$. Replace each gap $x$ by the conditional hard law with probability $1-e^{-Mx}$ of $+\infty$. The choices are independent on independent input branches. The transformed single cost is precisely $x$; the new innermost transform for a minimum of $j$ such inputs is
$$
             -M^{-1}\log[1-\prod_{i=1}^j(1-e^{-M x_i})].
$$
It lies between $\min_i x_i-(\log j)/M$ and $\min_i x_i$, by taking the largest failure probability and the sum of the failure probabilities. The two sums of pair minima transform exactly additively at this level, and the final minimum of the independent sums loses at most another $(\log 2)/M$ by the same estimate. Conditional on the Poisson counts the loss of the variable cost is thus at most $(1+N_++N_-)(\log 2)/M$. All original transforms are order preserving and commute with constants. The clause correction has the favorable sign. Hence the new hard-law $F$ is at least the old value less $(1+2\lambda)(\log 2)/M$, and is positive for some finite $M$.

At the augmented parameters maximize over **all hard laws** of finite $D_3$ as in FP §§1–4. This is important: the auxiliary hard laws do not have to be actual bounded trials. The hard type spaces are compact, all the estimates in FP apply on the restriction, and the update preserves hardness (take zero output on a zero denominator). Thus the variation towards $TP$ stays admissible. The live/dead and identification arguments give (1). For sufficiency use exactly FP §5, truncating and rescaling before returning to an actual finite trial. There is no comparison of positive energy *values* after this last step; it is the sign that is equivalent.

A common rescaling of the inverse parameters leaves all hard updates unchanged and rescales every transformed cost by the reciprocal factor. It therefore suffices to normalize $y_1=1$ if desired.

## 2. The shape law is explicit

The numerical leaf thresholds of CT are immaterial for hard inputs. Each leaf is either removed or untouched. A test $s$ can be regarded as a nested partition of its $n\ge1$ leaves. Its feature is the probability that all of them carry $+\infty$. The mass of **all** shapes of size $n$ is
$$
                          \frac1{ny_1}.                              \tag{2}
$$
Indeed one level-$l$ tree has leaf-count generating function $1-(1-z)^{y_l/y_1}$, by composition of CT's offspring generating functions. Summing the top list lengths $k$ with weight $1/(k y_l)$ gives $-\log(1-z)/y_1$.

Here is a direct way to draw the conditional shape on $n$ labelled leaves, ignoring sibling order. Start with the singleton leaves. For $j=2,\ldots,l$ in that order group the current $d$ blocks using an independent exchangeable partition with parameter $\theta=y_j/y_{j-1}$. The probability of a **specified** partition into $k$ groups of sizes $d_1,\dots,d_k$ is
$$
 \frac{\theta^{k-1}(k-1)!}{(d-1)!}
                  \prod_{i=1}^k \prod_{u=1}^{d_i-1}(u-\theta).       \tag{3}
$$
For the verification, given $d$ lower trees the ordered grouping has weights $1/(ky_j)$ times the product of the offspring probabilities
$\theta\prod_{u=1}^{d_i-1}(u-\theta)/d_i!$. Their sum over groupings before labelling is $1/(d y_{j-1})$, by the generating-function computation at this single step. Random labelling and forgetting group order gives a factor $k!\prod_i d_i!/d!$, yielding (3). Conditional on their count, lower trees are independent of this grouping; conditioning also on the total leaf count only changes their own law. Recursion proves the claim.

In particular the shapes are consistent on restriction to any subset of leaves. In (3) the next block joins group $i$ with probability $(d_i-\theta)/d$ or starts a new group with probability $k\theta/d$, as one checks by taking ratios. These sum to one. Exchangeability and induction up the hierarchy now give consistency even when restriction discards some of the intermediate blocks. Use the trivial shape when $l=1$.

## 3. Exact subset queries

For a fixed shape on $[n]$, write $s|_B$ for its restriction to $B$, $m_B=m(s|_B)$, with $m_\varnothing=1$. Write $p=m_{\{i\}}$, independent of $i$. On this shape no numerical threshold is needed, even in a transition. One pair warning covers every leaf in $B$ with probability $m_B^2$. The probability that the set of remaining leaves after one warning is precisely $C$ equals
$$
            \sum_{B\subseteq C}(-1)^{|B|}m_{([n]\setminus C)\cup B}^2. \tag{4}
$$
This describes the entire $K$ row by restriction, omitting $C=\varnothing$. The one-literal kernel $J$ uses the first rather than the second power. Likewise put
$$
 D_B=\sum_{\varnothing\ne A\subseteq B}(-1)^{|A|+1}m_A^2.
$$
Then $D_B$ is the probability of hitting at least one leaf in $B$ by one warning, so
$$
       r(s)=\sum_{B\subseteq[n]}(-1)^{|B|}e^{-\lambda D_B}.           \tag{5}
$$
Indeed the exponential is the probability that **not a single leaf of $B$ is hit** by the Poisson list. Using inclusion–exclusion over uncovered leaves gives (5). At two leaves with $m=m_{\{1,2\}}$ this becomes
$1-2e^{-\lambda p^2}+e^{-\lambda(2p^2-m^2)}$.

If $A_j(n)=\mathbb E_n m(s)^j$ averages over (3), $A_j(0)=1$, the averaged transition to exactly $k$ remaining leaves is
$$
 \binom nk\sum_{i=0}^k(-1)^i\binom ki A_j(n-k+i),\qquad j=1,2.       \tag{6}
$$
This uses consistency, not the assumption that the conditional shape given survival is fresh at fixed $n,k$. In general that assumption would be stronger. In particular $(A_j(n))_{n\ge0}$ is a moment sequence on $[0,1]$: the indicators that $j$ independent inputs simultaneously cover each leaf form a consistent exchangeable binary sequence by (3). Equivalently all its moment differences are nonnegative by the same counting as (6). For every shape $p^n\le m(s)\le p$. The lower bound follows recursively: conditional on the current parent, multiply over subtrees, applying the induction hypothesis at each child and Jensen to each corresponding power of a one-branch probability.

Thus the sign in (1) is the sign of the harmonic series
$$
 \sum_{n\ge1}\frac{\lambda A_2(n)-A_1(n)-(4\lambda/3)A_3(n)}{n}.      \tag{7}
$$
The nonlinear response still retains the **joint** features of the subforests in (5). Neither (6) nor the one-point moments alone are asserted to close the recursion.

## 4. A uniform truncation bound at bounded parameter ratio

Here consider fixed points eligible for (1), allowing also $F=0$. Write $D=y_1/y_l$ and let $B=y_l b(p_*)$ be the dimensionless single cost of a random root type $p_*$. This $B$ is a random variable, not a leaf subset. There is an explicit absolute constant $C$ (very large) for which
$$
                   \mathbb E e^B\le C,\qquad
 \sum_{n>N} \frac{A_1(n)}{n}\le
           \frac{DC}{1-e^{-1}}(N+1)^{-1/D}\qquad (N\ge1).            \tag{8}
$$
Thus the absolute tail of (7) is bounded by (8) times $1+\lambda+4\lambda/3$. In particular the dependence on $D$ cannot be silently dropped from this use of (8).

For the exponential moment, FP (4) gives
$\Pr(B>t)\le (c/t)^{1/3}$ with $c=4\log(3)/(3\delta)$, $\delta=10^{-3}$. The one-sided root bound of FP §3 and stationarity give a stochastic upper bound by a $\operatorname{Pois}(\lambda)$ sum of independent copies of $\min(B_1,B_2)$ (the transformed pair cost is at most either single cost). This domination remains valid with all $B$'s truncated above at $R$, since truncation of a sum is at most the sum of the truncations. Use $L=129/20$, $t_0=c(8L)^3$, $s_0=t_0^{-1}\log(1+1/(8L))$ and $M_R(s)=\mathbb E e^{s\min(B,R)}$. For $0\le s\le s_0$ integrate the squared tail of the truncated law up to and after $t_0$ to get
$$
 \log M_R(s)\le L\left[e^{s t_0}-1+\frac{M_R(s)-1}{8L}\right].
$$
The continuous function $M_R$ starts at one and cannot reach two by this bound. Pass to $R\to\infty$. If $M(s)=\mathbb E e^{sB}$, the same domination and $2\min(B_1,B_2)\le B_1+B_2$ imply $M(2s)\le\exp(L(M(s)^2-1))$. Iterate from $M(s_0)\le2$ to obtain $C$ at rate one. The argument actually gives all finite exponential moments.

Finally independently retain each hard success at a terminal input with probability $z=1-1/(N+1)$, resampling separately at each distinct leaf draw. This multiplies a size-$n$ feature by $z^n$. At level one the exponential of minus the transformed single cost times $y_1$ increases by at most $1-z$. At higher levels the operation on that number is first taking a power $y_j/y_{j-1}$ and then averaging over children. By subadditivity the increase at the root is at most $(1-z)^{1/D}$. Consequently the loss in the dimensionless root cost is at most $\log(1+e^B(1-z)^{1/D})$. Apply (2) to the original and thinned costs, and use $1-z^n\ge1-e^{-1}$ when $n>N$. This proves (8).

**Scope.** Equations (1)–(7) are exact for unbounded finite depth. The bound (8) is a mathematical uniformity statement for a bounded ratio, not a practical numerical cutoff and not a proof that only bounded ratios matter. In particular inserting the new innermost level in §1 may itself enlarge that ratio.

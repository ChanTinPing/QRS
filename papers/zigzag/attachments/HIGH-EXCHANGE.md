# Zigzag XI. Linear vertex tags at the exchange of the two scales

This is the two-count comparison, for **any** sequence $\phi\to\delta$ with $1/3<\delta\le1/2$. In particular $\delta=1/2$ allows either approach and repeated crossings. We follow the idea of randomized vertex weights and a count-dependent cutoff in [HHKK §5](https://hexagonmath.org/pdf/2611.00582v1#page=12), using instead linear **tag probabilities**, a separate tilt on each edge, and a common fresh product graph before repair. This removes the no-largest-set conditioning, the containment terms and the spatial covariance remainder. The overlap cancellation and the count cutoff must both still be proved.

## 1. A single residue and its weight

Use [IX](HIGH-MENU.md)'s notation $(\mu,M,K_\mathcal A,K_n,S_0,w_a,w_b)$. In the good menu choose **one** maximum matching deterministically, without reading the fresh graph, and use its residue of size $x=n-as_*$. For fixed $z\in\mathbb R$, $\epsilon>0$, test
$$
                       K=\lceil K_\mathcal A+(-z+\epsilon)w_b\rceil.
$$
Here $w_b$ uses $S_0$, not a radius read from a random count. Take the rounded profile of VI at $(x,K-s_*)$ of cap $b$, with $k$ top classes, $P$ placements, $f$ internal pairs, $E=P q^f$, $q=p=1/2$. On this residue abbreviate
$$
 \begin{split}
 Q&=\binom b2,\quad N=\binom x2,\quad m=\mu_b(x),\quad
 \beta=k/m,\quad S=k^2/m,\quad R_3=m\beta^3,\quad
 \Lambda=b^2 S^2/x,\\
 T_0&=f/(qN),\qquad B=pf^2/(qN).
 \end{split}
$$
Thus $\beta=n^{-\delta+o(1)}$ and $S=n^{1-\delta+o(1)}$. Equations (3),(5) of IX and VI's rounding estimate imply
$$
                   \log E\ge S/2+(-z+\epsilon/2)\sqrt S              \tag{1}
$$
for large $n$. In particular the $n^{o(1)}$ log cost of keeping one matching is negligible **also when $\delta=1/2$**. In the rest of this note $L^C$ denotes an arbitrary fixed power of $L=\log n$, which can change at each appearance. We use repeatedly
$$
         (n\beta^3+m\beta^4)L^C=o(1),\qquad
       (n\beta^2+R_3+\Lambda+1)L^C=o(\sqrt S).                      \tag{2}
$$

For each vertex take an independent mean-zero variable $\omega_v$ supported on $-1/(4b),4b$, hence of variance one. For a $b$-set $U$ let
$$
 d_U=\sum_{v\in U}\omega_v,\qquad
 z_U=\beta(1+d_U),\qquad \gamma_U=-\log(1-z_U),\quad
                3\beta/4\le z_U\le(1+4b^2)\beta .
$$
Use $J=\sum q^Q z_U$, $J_e=\sum_{U\supset e}q^Q z_U$ as in [X §1](HIGH-SINGLE.md), restricted to the residue. The graph weight is
$$
 W=\mathbb E_\omega\exp\left\{
  \sum_{e\subset V}(T_0-J_e/q)(X_e-p)-\sum_U\gamma_U I_U+J
                          \right\}.                                \tag{3}
$$
Here $I_U$ indicates that all its internal edges are absent and $X_e$ indicates a present edge. Each edge field has absolute value $O(L^C/n)$; it need not be positive. The remaining factor at a fixed field is increasing in present edges. Thus for an uncut proper-partition term, any specified $s$ further absences cost at most $q^s\exp(O(sL^C/n))$. This follows by Harris after the product odds tilt, and remains valid under the posterior mixture of the fields. For $s=O(b^2)$ the factor over $q^s$ is $1+o(1)$, so the relevance restrictions of VI §2 remain valid (use the resulting constant in each witness bound). For $s=O(nL)$ the log cost is at most a fixed log power, which is harmless in VI §§4–5.

By X (1) the single mean at any placement $\pi$ is
$$
      \mathbb E[\mathbf1_{A_\pi}W]=(1+o(1))M_1,\qquad
              M_1=q^f e^{-B/2}(1-\beta)^k,                          \tag{4}
$$
where $A_\pi$ is properness. Indeed the effective field is exactly $T_0$, and the top classes are disjoint so the forced tag factors average to $(1-\beta)^k$. In particular $P M_1=E\exp(-S+o(\sqrt S))$.

## 2. The pair envelope and its local calculation

For two proper placements let $g$ count common internal pairs, $j$ the identical top classes, and $D$ the number of points in both unions of top classes. Use independent copies $\omega,\omega'$ in the two weights. Let $\mathcal F$ be the $2k-j$ distinct top classes of the pair. Replace the product weight on this pair by the **envelope** of X (1): drop the two negative tags on every $b$-set having at least two forced pairs but not wholly forced. All field-dependent centering terms stay unchanged. This increases the unaveraged integrand pointwise. Its expectation including properness, divided by $M_1^2$, is
$$
  2^g\exp(-B+2pT_0g+o(1))\,\mathcal R,\quad
 \mathcal R=\frac{\mathbb E_{\omega,\omega'}\big[
          e^Z\prod_{U\in\mathcal F}(1-z_U)(1-z'_U)\big]}
                    {(1-\beta)^{2k}},\qquad
              Z=\sum_U q^Q z_U z'_U.                               \tag{5}
$$
Indeed the joint tag probability is $z_U+z'_U-z_Uz'_U$. The effective edge field differs from $2T_0$ by at most $O(m\beta^2L^C/n^2)$, costing $o(1)$ in the linear and quadratic terms of X (1). This is an equality, to relative error $1+o(1)$, for the envelope; we will later use this distinction for count events.

We claim, uniformly in both placements,
$$
 \begin{split}
  \log\mathcal R&=-S+2\beta j-R_3+2\beta^2D-\tfrac52\Lambda+o(1)
                                       &&(j\le 10 S),\\
  \log\mathcal R&\le S+o(S)            &&(\text{all }j).
 \end{split}                                                       \tag{6}
$$
Let $c_v$ count the distinct members of $\mathcal F$ using $v$. Then $c_v\in\{0,1,2\}$, $\sum c_v=b(2k-j)$ and $\sum c_v^2=b(2k-j)+2(D-bj)$. Set $s=bS/x=O(\beta)$. Linearity of tag probabilities gives the exact expansion
$$
 \begin{split}
 Z={}&S+s\sum_v(\omega_v+\omega'_v+\omega_v\omega'_v)\\
  &+\frac{S b(b-1)}{x(x-1)}
       \left[(\sum_v\omega_v)(\sum_v\omega'_v)-\sum_v\omega_v\omega'_v\right].
 \end{split}                                                       \tag{7}
$$
In the forced product expand the logarithms through second order; the total cubic error is $O(n\beta^3 L^C)=o(1)$. The constant and linear terms from the first order are $-2\beta(2k-j)$ and $-\beta\sum c_v(\omega_v+\omega'_v)$. Combine the local random terms into
$$
       L_v=(s-\beta c_v)(\omega_v+\omega'_v)+s\omega_v\omega'_v .
$$
These are independent, centered, of absolute size $O(\beta L^C)$. Summing their log exponential moments gives
$$
      \sum_v\big[(s-\beta c_v)^2+s^2/2\big]+o(1)
           =\tfrac32\Lambda-2s\beta\sum c_v+\beta^2\sum c_v^2+o(1).
$$
The remaining quadratic term from the forced tags contributes $-\beta^2(2k-j)(b+1)+o(1)$, its original mean, and the off-diagonal line of (7) contributes $o(1)$.

For precision on these last two assertions, tilt each independent pair $(\omega_v,\omega'_v)$ by $e^{L_v}$. The density ratio per pair is $1+O(\beta L^C)$ and the mean of either coordinate is now $O(\beta L^C)$. The forced quadratic term has coordinate differences $O(\beta^2 L^C)$, so its mean displacement is $O(n\beta^3 L^C)$ by telescoping the one-site laws; its centered log exponential moments at any fixed multiples are $O(n\beta^4 L^C)$ by bounded differences. For (7) the coefficient is $O(\beta L^C/n)$. The product of sums is bounded by half the sum of squares; each sum has mean $O(n\beta L^C)$ and centered subgaussian variance proxy $O(nL^C)$. Thus the log exponential moment of the absolute off-diagonal term at each fixed multiple is $O((\beta+n\beta^3)L^C)=o(1)$, by integrating the subgaussian tail for the square. The subtracted diagonal is bounded directly. Hölder and Jensen give the asserted $o(1)$ net log errors.

Finally $-2k\log(1-\beta)=2S+R_3+o(1)$. For $j\le 10S$, all $O(\beta^2 b j)$ terms are $o(1)$ by (2), while $s\beta bk=\Lambda$. Substitution gives (6). For general $j$ the same expansion has main term $-S+2\beta j$ with error $O(n\beta^2 L^C)=o(S)$.

## 3. Averaging the sparse envelope

Use VI (3), keeping only pairs satisfying that deterministic consequence of the two one-sided witnesses. In the sparse part, all identical classes together cover fewer than $x/L^3$ points. We prove that the sum of the pair envelopes over this part is at most $(1+o(1))(P M_1)^2$.

Fix the first placement. Extract the $j$ identical top cells, paying exactly the following factor in the count with $2^g$, before excluding further top coincidences:
$$
 Q_j=\frac{(k)_j^2(b!\,2^Q)^j}{j!(x)_{bj}}
   =\frac{S^j}{j!}\left(\frac{(k)_j}{k^j}\right)^2
                         \frac{(x)_b^j}{(x)_{bj}} .                 \tag{8}
$$
Nontrivial cells remaining have sizes at most $b-1$. For all $bj\le x/L^3$, $Q_j\le(S^j/j!)e^{O(j/L^2)}$. For $j\le10S$, Taylor expansion of the falling factorials yields
$$
       Q_j=\frac{S^j}{j!}
       \exp\left\{\left(\frac{b^2}{2x}-\frac1k\right)j^2+o(1)\right\}.
                                                                    \tag{9}
$$
Here $j/k+b^2j/x=o(1)$ and $j^3/k^2+(bj)^3/x^2=o(1)$ by $\delta>1/3$.

For a crude residual bound, the sum of $2^{g_{\rm rem}}$ over uniform residual placements is at most $\exp(O(L^2))$ with a tail factor $\exp(-x^{\zeta-o(1)})$ if the nontrivial residual cell occupancy exceeds $x^\zeta$. Here $g_{\rm rem}$ excludes extracted cells, and choose
$$
                          1-2\delta<\zeta<\delta .
$$
Indeed the activity and falling-denominator proof of VII §3 applies with only sizes through $b-1$: the top endpoint is $n^{-\delta+o(1)}$ by $\mu_{b-1}(x)=n^{2+\delta+o(1)}$. Near-top remaining cells have total size at most $x/L^3+O(L^4)$ by VI (3); the denominator correction from the already extracted points is $e^{O(i/L^3)}$ per such cell of size $i$, and all small cells can still use $e^{O(i)}$. The charge $e^{i/b}$ gives the tail. Consequently $j>10 S$ is negligible by (6), (8) and $S^j/j!\le(e S/j)^j$; the remaining field and edge factors there are bounded by $e^{S+o(S)+O(L^2)}$. For $j\le10 S$, (6) and (9) cancel the $e^S$ scale in the sum over $j$ up to $\exp(O(n\beta^2 L^C+L^C))$, so the residual tail is negligible too.

On the remaining range the denominator for assigning $u\le x^\zeta$ residual witness points is $x^u(1+o(1))$ since $u^2/x+bju/x=o(1)$ by the choice of $\zeta$. As in VII, optionally record each actual size-two cell using $2=1+1$; record every larger nontrivial residual cell with its full multiplier. Having assigned these groups, upper-bound by dropping the remaining cell restrictions. In the resulting uniform completion the intersection $D$ of the top unions is a prescribed count plus a hypergeometric variable. Its mean is $(bk)^2/x+O(bj+u)$, since fixing $bj+u$ points and slots changes this expectation by at most a constant times that number. At argument $2\beta^2$ the centered exponential moment is $1+o(1)$ by permutation bounded differences, since $n\beta^4=o(1)$. Also $\beta^2(bj+u)=o(1)$. Thus averaging $e^{2\beta^2D}$ costs $e^{2\Lambda+o(1)}$ uniformly in these assignments. The size-two activity is at most $f^2/N+o(1)=B+o(1)$, and larger activities total $o(1)$. This cancels the edge exponent in (5), since $T_0 g=o(1)$ on this range, and leaves the bound
$$
 \sum_{j\le10S}\frac{S^j e^{-S}}{j!}
  \exp\left\{2\beta j+
       \left(\frac{b^2}{2x}-\frac1k\right)j^2-R_3-\Lambda/2+o(1)\right\}.
                                                                    \tag{10}
$$
The expression in braces without $o(1)$ vanishes at $j=S$ since $\beta S=S^2/k=R_3$. Its Lipschitz constant up to $10S$ is $O(\beta L^C)$, whose square times $S$ is $o(1)$ by (2). Under a Poisson variable of mean $S$ the exponential of this Lipschitz constant times the absolute centered variable tends to one in mean (use the two signed exponential moments at twice the constant and convergence in probability). This proves the sparse bound.

## 4. The common count event

On this fresh residue use $Y=(\sum_{|U|=b} I_U-m)/\sqrt m$. Its ordinary law tends to the standard normal by IX §5. Under each **normalized weighted single law** of (4) and each **normalized pair envelope** remaining after the tails of §3,
$$
                         \Pr\{Y\ge z\}=1-\Phi(z)+o(1)              \tag{11}
$$
uniformly, where $\Phi$ is the standard normal distribution function. We give the argument because an upper bound on Laplace transforms of an unnormalized pair sum alone would not establish (11).

First in the pair envelope count only the retained $b$-sets (generic or fully forced), still subtracting $m$; call the statistic $Y_{\rm ret}$. In a single law count everything. To multiply by $\exp(-t Y_{\rm ret})$, $t\ge0$ fixed, add $\eta=t/\sqrt m$ to each tag exponent in X (1), leaving the actual omitted tags omitted on its left. In the single calculation use the equality version with all tags. The overall centering contributes $+\eta m$. Let $J_*$ be $J$ in a single or $J+J'-Z$ in a pair. Then the effective fields change by at most $O(\eta m L^C/n^2)$, costing $o(1)$ since $\sqrt m L^C/n=o(1)$. The additional log term in the field integral is
$$
 \eta m-(1-e^{-\eta})(m-J_*)-\eta|\mathcal F|
              =t^2/2+\eta(J_*-|\mathcal F|)+o(1),                 \tag{12}
$$
with $|\mathcal F|=k$ in a single. Since $Z\le S L^C$ and $j\le10S$, both multiplied by $\eta$ are $o(1)$. The term $J-k=(kb/x)\sum_v\omega_v$ and its primed version cost $o(1)$ in log exponential mean at argument $\eta$: under the independent local tilts in §2 the sums have means $O(n\beta L^C)$ and centered variance proxies $O(n L^C)$, with $\eta n\beta L^C+\eta^2 n L^C=o(1)$. The error terms controlled under those tilts still cost $o(1)$ jointly by Hölder and Jensen. For a single the same proof uses just local tilt $-\beta\mathbf1_{\{v\text{ in a top class}\}}\omega_v$ and the corresponding forced quadratic remainder. The normalized Laplace transforms therefore tend to $e^{t^2/2}$. This implies weak convergence: exponentially tilt at any fixed strictly negative argument, use convergence of moment generating functions in a neighborhood of zero, and undo that tilt on compactly supported continuous functions. The resulting vague limit has total mass one.

We verify that the omitted count in a proper pair envelope is $o_{\mathbb P}(\sqrt m)$. Uniformly in both fields, its expected value is at most $1+o(1)$ times the sum over the omitted $U$ of $2^{-Q+|R[U]|}$, since the free odds have field $O(L^C/n)$ and the retained tag reweighting is increasing. Here $R$ is the graph of forced pairs. We give a direct bound $n^{o(1)}$ for this sum.

Use the rows and columns as bases, merging a row and a column into one base when their intersection has size $>C_1\sqrt L$ as in VI (3). Such mergers are disjoint at the class level, and each merged base has size at most $b+1$. Only $O(L^3)$ are nonidentical mergers. Sets wholly in one base are fully forced except possibly in a nonidentical merger, which gives $O(bL^3)$ candidates in all. Otherwise expand over at least two marked edges of $R[U]$, using $2^r\le4(2^r-1-r)$ for $r\ge2$. As in IX §3, connected supports of size $i$ pay $(b)_i/(x)_i$ and have at most $x(8b)^{i-1}$ locations. Distinct bases meet in $O(\sqrt L)$ points, each point is in at most two bases, and exterior adjacency into a base is $O(\sqrt L)$ (every edge belongs to a base). The common-neighbor sum for a support with largest base intersection $h$ now gives $e_R\le hi/2+O(i^{3/2} L^{1/4})$: each pair has $O(\sqrt L)$ common neighbors outside supporting bases by their intersections, and pairs with multiple bases have maximum degree $O(\sqrt L)$. Thus for $h\le.55b$ the total activity through size two is $n^{-1+o(1)}$ at size two and at most $n^{-2+o(1)}$ for all sizes at least three, using the bounded-size estimate directly and the displayed edge bound for growing sizes. For $h>.55b$ bound the inside contribution by
$$
               O(x)\binom{b+1}h (b)_h 2^{\binom h2}/(x)_h .
$$
The full size is excluded, and $h=b-1$ costs $n^{-1-\delta+o(1)}$; each further downward step gains a power of $n$. Extra $r=i-h$ exterior vertices cost $(O(i b^2/x)2^{r/2+O(\sqrt L)})^r$ by connected growth. Therefore two marks cost at most $n^{-2+o(1)}+n^{-1-\delta+o(1)}$ including the two-pair option. Multiply by $m$ and add the exceptional mergers to obtain the bound. This proves (11) for the full count by Markov and continuity. All arguments work along arbitrary deterministic sequences of the retained pairs, giving the indicated uniformity.

## 5. A count-dependent upper truncation

Choose $0<\kappa<\epsilon/2$. On $\{Y\ge z\}$ retain only weights satisfying
$$
                    W\le e^{-S/2-z\sqrt S+\kappa\sqrt S}.            \tag{13}
$$
This loses $o(1)$ of the normalized single mean. Indeed,
$$
        \mathbb E[\mathbf1_{A_\pi}W^2 e^{\beta(\sum I_U-m)}]/M_1
                             \le e^{-S/2+o(\sqrt S)}.              \tag{14}
$$
To see this, in X (1) the combined exponent of two field copies on one placement is $\gamma_U+\gamma'_U-\beta\ge\beta/2$. The resulting effective edge field is $O(L^C/n)$, so all edge corrections cost $O(L^C)$. For the tag centering use
$$
 z_U+z'_U-\big(1-e^\beta(1-z_U)(1-z'_U)\big)-\beta
                   =-\beta^2/2+\beta^2 d_Ud'_U+O(\beta^3 L^C).
$$
Summing against $q^Q$ gives $-S/2$ plus the bilinear terms of (7) and $O(R_3 L^C)$. Fully forced tags contribute
$-S-\beta\sum_{v\text{ in top classes}}(\omega_v+\omega'_v)+O(n\beta^2 L^C)$.
The local linear and bilinear log moments cost at most $O(n\beta^2 L^C)$ by the independent tilt calculation in §2; the off-diagonal term again costs $o(1)$. Division by (4) and (2) give (14). Since $\beta\sqrt m=\sqrt S$, Markov under the weighted single law on $Y\ge z$ proves the truncation claim.

## 6. Positive moment, transfer, and all-sequence conclusion

Let $Z_0$ sum proper terms with weight (3) after (13), the common condition $Y\ge z$, and the one-sided restrictions of VI §2. By (4), (11) and (14),
$$
              \mathbb E Z_0/(P M_1)=1-\Phi(z)+o(1).
$$
In the sparse pair upper bound we enlarge the integrand to the envelope **while retaining the actual common count event**. Equations (10) and (11) give a contribution at most $1-\Phi(z)+o(1)$ to the second moment divided by $(P M_1)^2$; the two discarded upper tails were already $o(1)$ without this count event.

In the middle and near ranges apply VI §5 with the extra fixed log power allowed in §1. Fixing the first placement, keep its **uncut** weighted proper law and bound the second weight by (13). This is valid because the surviving pairs still satisfy VI (3) as a deterministic constraint. The middle contribution is negligible by its $\exp(-\Omega(n/L^3))$ factor even after $e^{O(S)}$. For the near range the normalized cost is at most
$$
 \frac{\exp(-S/2-z\sqrt S+\kappa\sqrt S+O(L^C))}{P M_1}
       \le\exp\big[-(\epsilon/2-\kappa)\sqrt S+o(\sqrt S)\big]=o(1)
$$
by (1). Consequently
$$
            \mathbb E\big[(Z_0/(P M_1)-\mathbf1_{\{Y\ge z\}})^2\big]=o(1),
$$
since the first sum already vanishes off this event, whose probability tends to $1-\Phi(z)$. This is precisely IX (10), and the uncut law satisfies the required absence comparison. Its repair gives $\chi\le K_\mathcal A+(-z+2\epsilon)w_b$ except on probability $o(1)$ on the event $Y\ge z$.

In the coupling of IX §5 the actual full count $Y_b$ differs from this single fresh-residue statistic by $o_{\mathbb P}(1)$. Hence we may replace the cutoff event by $Y_b\ge z$ at an $o(1)$ probability cost. Combining with IX (7) on $Y_b\le z$, taking a finite grid of $z$ on each fixed compact interval, and then using tightness and arbitrarily small $\epsilon$ yields
$$
                   \chi=K_\mathcal A-w_b Y_b+o_{\mathbb P}(w_b).
$$
More explicitly, the grid need not use different coupled graphs: the chosen matching and the fresh conditional repair kernel depend only on the menu, not on $K$ or $z$, and the event comparisons are statements about the actual joint marginal of $\chi$ and the counts.

By IX (4) and (9) it follows that
$$
 \frac{\chi-K_n}{\sqrt{w_a^2+w_b^2}}\ \Longrightarrow\ N(0,1)
                      \qquad(1/3<\delta\le1/2).                     \tag{15}
$$
Indeed the two error terms are $o_{\mathbb P}(w_a)$ and $o_{\mathbb P}(w_b)$, each negligible on this scale. For **every** subsequence the two normalized deterministic coefficients admit a further subsequence converging to a unit vector, and either linear combination of the independent standard normal limits in IX is standard normal. No regularity of the ratio of the two amplitudes, particularly when $\phi\to1/2$, is needed.

For $1/2<\delta<1$ use [X (4)](HIGH-SINGLE.md) on scale $w_a$. These scales have exponents $\max(\delta,1-\delta)/2$ in their respective ranges. Tightness and continuity give the upper and lower windows there. The limits $[0,1/3]\cup\{1\}$ are treated by [VIII](LOWER-COMPARISON.md), including both directions at $1/3$. The final subsequence and median argument of [IV §5](ZIGZAG.md) gives the two assertions of the full-sequence zigzag conjecture. This is an internal proof submission; it does not assert a full-sequence normal limit, human review or priority. Unlike IV's original external interface list, the replacement modules V–XI do not require an unproved colorability-to-root comparison.

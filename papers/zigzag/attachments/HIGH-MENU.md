# Zigzag IX. The largest-class menu in the ordinary graph

We give a direct route to the two high-phase windows motivated by [HHKK §§4–5](https://hexagonmath.org/pdf/2611.00582v1#page=9). This part treats the root, the exclusion below it and the interface for transferring positive constructions. Instead of planting in a no-large-set background, take a **fresh product graph** and use the monotone conditional repair from [VII §5](SPARSE-AND-REPAIR.md). In particular a fluctuation read out on the fresh graph can still be used for the graph with the exact list of largest classes. The positive second moments are separate.

## 1. Scales

Write $p=q=1/2$, $L=\log n$, $A=2/\log2$, and take a deterministic sequence with $\phi=\{\alpha_0\}\to\delta\in(1/3,1)$. Use $a=\lfloor\alpha_0\rfloor$, $b=a-1$,
$$
 \mu=\mu_a(n)=n^{\delta+o(1)},\qquad M=\mu_b(n)\asymp n\mu/a.
$$
Let $K_0$ be the real cap-$b$ root of $L_0(n,K_0,b)=0$ near $n/K_0=u_0(n)$, with the notations of [IV](ZIGZAG.md) and [VI](LEFTOVER-PROFILES.md). Its existence and slopes follow as in VIII §1. Let $k_0=K_0\pi_b$ be the smooth top-class count at that root and set
$$
 S_0=k_0^2/M=n^{1-\delta+o(1)},\quad
 d_n=aL,\quad w_b=\sqrt{S_0}/d_n,\quad w_a=(1-\phi)\sqrt\mu/a.
                                                                    \tag{1}
$$
Let $\mathcal A$ be the actual independent $a$-sets of the graph, with $T=|\mathcal A|$. For $N_s$ matchings of size $s$ in this menu put
$$
 \begin{split}
 H_K(s)&=L_0(n-as,K-s,b)-S_0/2,\\
 F(K,\mathcal A)&=\log\sum_s N_s\exp H_K(s).
 \end{split}                                                       \tag{2}
$$
In particular the correction $S_0$ is frozen once, not differentiated at a changing residue. Let $K_\mathcal A$ be the root in $|K-K_0|\le R_n=(\mu+S_0)L^3$, extended arbitrarily on exceptional events.

Uniformly throughout this bracket, $0\le s\le 2\mu$, with $x=n-as$, $j=K-s$,
$$
 \begin{gathered}
 \partial_K H_K=(1+o(1))d_n,\qquad
 H_K(s+1)-H_K(s)=(1-\phi+o(1))L,\\
 \frac{k^2}{\mu_b(x)}=S_0+O(n^{\max(0,1-2\delta)+o(1)})
                                  =S_0+o(\sqrt{S_0}),              \tag{3}
 \end{gathered}
$$
for $k$ the rounded top count at $(x,j)$ in VI. Indeed $x/j=u_0(x)+o(1)$ and the upper profile range of VI holds. The bounded centered tilt and the first derivative in IV §2 apply. The insertion ratio for $a$ is comparable to $j/\mu_a(x)$ with $\mu_a(x)=(1+o(1))\mu$. For the top count, the mean changes by $O(L^2 R_n/n)$ and the tilted variance is bounded below, so $|k-k_0|=O(L^2R_n)$, also for the smooth count. Finally $|\mu_b(x)/M-1|=O(a^2\mu/n)$. These give (3) since $\delta>1/3$. All estimates remain true using $M$ in place of $\mu_b(x)$ in the last line.

## 2. A deterministic center and random root

The size-$a$ indicators can be coupled in their entirety to independent Bernoulli indicators with failure probability $o(1)$ by the predecessor-neighbor argument of VIII §3: the sum of neighboring joint probabilities is at most
$$
                n^{2\delta-2+o(1)}+n^{\delta-1+o(1)}=o(1)
$$
by the two-label bound of III §2. In particular $T$ is asymptotically standard normal after centering by $\mu$ and scaling by $\sqrt\mu$ (use the binomial central limit theorem); conditional sampling in the independent model is uniform without replacement and can be replaced by iid labels by the birthday bound. There are no larger independent sets with high probability by $\mu_{a+1}(n)=n^{\delta-1+o(1)}$.

With high probability all incidence components have bounded size and distinct labels meet in at most one point. For the first statement, conditional on $T\le2\mu$ in the iid model, the probability of the adjacencies of any fixed tree on $l$ indices is at most $(a^2/n)^{l-1}$ by successively removing leaves. The union bound $O_l((2\mu)^l(a^2/n)^{l-1})$ tends to zero for large enough fixed $l$. The second follows already from the joint-probability estimate. Write $H$ for all pairs in the labels. Thus $\Delta_H=O(a)$, an exterior vertex has bounded adjacency into a base (one $a$-set), and common neighbors outside supporting bases are bounded, since there are boundedly many bases in the component and distinct ones have intersections of size at most one.

Let $K_n$ be the zero of $\mathbb E F(K,\mathcal A_{\lfloor\mu\rfloor})$ where the argument is an iid list of the indicated size. This and $K_\mathcal A$ exist uniquely in the bracket whenever the list has at most $2\mu$ entries: use the empty term, at most $2^{2\mu}$ terms, and (3). Then
$$
           K_\mathcal A=K_n-w_a(T-\mu)/\sqrt\mu+o_{\mathbb P}(w_a). \tag{4}
$$
Indeed replacing one label changes the log by $O(L)$ by deletion, and by zero if both realizations are isolated from all the other labels. Thus at each fixed count $t\le2\mu$ the variance is $O(t^2 a^2 L^2/n)=o(\mu L^2)$ by Efron–Stein. Adding an isolated label raises the log by $(1-\phi+o(1))L$ by adjoining it to every previous matching. The exceptional probability $O(ta^2/n)$ and the $O(L)$ bound give the same drift in expectation. Telescope to any count within a fixed multiple of $\sqrt\mu$ at $K_n$, use tightness of the count and then the slope. This proves (4).

When $\delta\le1/2$ there is also a single matching approximation. Select a maximum matching deterministically from the list, of size $s_*$. The pair expectation gives $T-s_*\le n^{o(1)}$ with high probability since $\mu^2a^2/n\le n^{o(1)}$. Uniformly in the bracket,
$$
              0\le F(K,\mathcal A)-H_K(s_*)\le n^{o(1)}.           \tag{5}
$$
Indeed the virtual full value $H_K(T)$ differs from $H_K(s_*)$ by $n^{o(1)}$ and the sum over all subsets, ignoring feasibility, exceeds its exponential by a factor at most $(1+n^{-1+\delta+o(1)})^T$ by (3). For $\delta>1/2$ we will keep the entire menu.

### Direct concentration and interval bounds for the corrected log sum

The following route avoids the deterministic center calculation (4). It works with the actual largest-set graph throughout. Write $F_0(K,G)$ for the *uncorrected* truncated log sum over $a$-matchings with $20as\le n$, and take deterministic $\eta=n^{-\delta+o(1)}>0$ and $z$. Set
$$
 X(K,G)=F_0(K,G)+\eta X_b(G)+z,\qquad
 R=\max(\sqrt\mu,\eta\sqrt M)=n^{\operatorname{zig}(\delta)+o(1)}.
$$
The candidate for application to (2) is $\eta=k_0/M$, $z=-\eta M-S_0/2$. The following properties are independent of this choice. Fix any deterministic $K$ in the bracket $2\le a-n/K\le5$.

* For any $q>\operatorname{zig}(\delta)$, $|X-\mathbb E X|\le n^q$ with high probability. Indeed a single insertion changes $F_0$ by at most $L_*=n^{o(1)}$ by the same upper ratio as VIII. Both $L_* T + F_0$ and $L_* T - F_0$ are decreasing functions of the graph edge set. Their covariance is nonnegative by the product inequality, proved by induction over coordinates. Expanding it gives $\operatorname{Var}F_0\le L_*^2\operatorname{Var}T$. For any size with mean $n^{p+o(1)}$, $p<2$, the pair estimate of VIII bounds the count variance by twice its mean. Apply the square inequality to the sum and then Chebyshev.
* Every interval of length $o(R)$ has probability $o(1)$, uniformly in its position. If the second term controls $R$, plant an independent $b$-set. This increases the score by at least $\eta$ unless that label was already present. The planting argument applies directly to $X/\eta$. If the first term controls $R$, plant an independent $a$-set. With high probability $20(T+1)a^2\le n$, so at least half the possible plantings avoid all current labels. On such plantings every matching permits insertion with weight ratio at least one, since the ratio lower bound has order $n^{1-\delta+o(1)}$. Hence the truncated score increment is bounded below by a positive constant on at least half the plantings. The clipped drift argument again applies. At $\delta=1/2$ one may take both bounds at twice the interval length scaled by the corresponding fraction of $R$, covering switches between the two scales.

[Menu.lean](../../../lean/lean-4.34.1/Response/Zigzag/Menu.lean) proves both assertions as `Replica.Menu.concentrates` and `Replica.Menu.spread`. They do not use a normal approximation. Comparison with the ordinary chromatic number is a separate step.

[Inversion.lean](../../../lean/lean-4.34.1/Response/Zigzag/Inversion.lean) gives a sufficient comparison for the high-phase window (`Menu.window`). Suppose that with high probability $2\le a-n/\chi\le4$ and $|X(\chi,G)|\le r_n$ for deterministic $0\le r_n=o(R)$. Evaluate the score at a deterministic median of $\chi$, clipped to the larger bracket. On the good event where this score deviates from its mean by at most $n^{\operatorname{zig}(\delta)+\epsilon/2}$ and the comparison holds, any two graphs with chromatic numbers bracketing the median have chromatic numbers within $2(n^{\operatorname{zig}(\delta)+\epsilon/2}+r_n)$ of each other by the unit lower slope. Both halves have good representatives, yielding the upper window. For the lower window clip the interval's left endpoint instead. The upper slope $n^{o(1)}$ puts the score there within $r_n+n^{\operatorname{zig}(\delta)-\epsilon+o(1)}=o(R)$ of zero on every good graph in the interval. Use the preceding interval bound. The resulting `of_two` theorem still requires `AboveComparison` for the other phases and this `MenuComparison` for the high phase.

## 3. What the holes can change

Let $D$ be avoidance of all further $a$-labels in the product law after forcing $H$ absent. All estimates in this section hold uniformly on the preceding good menu event, which also requires $T\le2\mu$. Write $h_U=|H[U]|$ and $Q_i=\binom i2$. The following three bounds will be used:
$$
 \begin{split}
 \sum_{|U|=a,\ U\notin\mathcal A}q^{Q_a}(2^{h_U}-1)&=o(1),\\
 \sum_{|U|=b}q^{Q_b}(2^{h_U}-1)&\le n^{\delta+o(1)}=o(\sqrt M),\\
 \log\mathbb E_\pi 2^{|H\cap I_\pi|}&\le n^{o(1)}.                 \tag{6}
 \end{split}
$$
In the last line $\pi$ is a uniform placement of any cap-$b$ profile on a residue of order $x=n-O(a\mu)$ with $O(n/a)$ classes, $I_\pi$ its internal pairs.

For details, expand in nonempty marked subsets of $H$ as in V §2 and VIII §4. For one test set of size $u=a,b$ the placement factor of a connected support of $i$ points is $(u)_i/(n)_i$; for the partition use $O(n/a)(b)_i/x^i$. The latter denominator can be used jointly with a factor $(1+o(1))$ **per support**, since at most $aT$ points participate: $x^z/(x)_z\le\exp(O(zaT/n))$ and $i\le b$. Disjoint test-set inclusion costs are submultiplicative.

There are at most $aT(4\Delta_H)^{i-1}$ possible connected supports. For bounded $i$ the summed test-set activity is at most $n^{\delta-i+o(1)}$ and the partition bound has one further factor $n^{1+o(1)}$. For growing $i$ with largest base intersection $j\le.55a$, the common-neighbor estimate of V gives at most $.55i+o(i)$ additional exponent. For $j>.55a$ use the inside costs
$$
        T\binom aj (u)_j 2^{\binom j2}/(n)_j
 \quad\text{or}\quad
        O(n/a)\, T\binom aj (b)_j 2^{\binom j2}/x^j
$$
respectively. Extra $r=i-j$ points cost at most $(O(ia\Delta_H/n)\,2^{r/2+O(1)})^r$, since each sees boundedly many points in that base. Each downward step from the largest $j$ gains a power of $n$, the first one $n^{-1+o(1)}$. At size $u=a$ the top $j=a$ is excluded for a nonlabel, and the $j=a-1$ activity is at most $n^{-1+o(1)}$. At size $u=b$ the top $j=b$ costs at most $n^{o(1)}T/M=n^{-1+o(1)}$. The partition top activity is at most $n^{1+o(1)}T/\mu_b(x)=n^{o(1)}$. Summing the exponential series (minus the empty term for the first two bounds) proves (6).

The first line gives $\Pr(D)\ge e^{-\mu-o(1)}$ by Harris: the sum of individual probabilities is at most $\mu+o(1)$ and the sum of their squares is $o(1)$ by the same estimate. On the other hand every neutral $a$-set, avoiding a given graph of $O(nL)$ pairs, has full product probability and these neutral sets retain total mean $\mu-o(1)$ by symmetry. The relevant avoiding graph below is $H\cup I_\pi$.

## 4. Negative comparison at a count cutoff

### A weighted deletion bound on the exact fibre

There is a direct alternative to estimating the probability of $D$ separately. Let $\mathcal G_Y$ be the graphs with exact $a$-menu $Y$, and let $E$ be the pairs required absent for a given partition. Take any family $U$ of $b$-labels whose internal pairs lie in $E$. Set $J$ equal to all $b$-labels avoiding $E\cup H$ in pairs. Write $q_i=2^{-Q_i}$, $p_u=2^{-|I_u\setminus H|}$ for $I_u$ the internal pairs of $u$, and $j(s,t)=|s\cap t|$. For $\eta\ge0$, let $\lambda=1-e^{-\eta}$ and set
$$
 B_s=\sum_{u\notin Y,\ |u|=a,\ j(s,u)\ge2} p_u 2^{Q_{j(s,u)}}
  + \eta \sum_{t\ne s,\ |t|=b,\ j(s,t)\ge2}q_b 2^{Q_{j(s,t)}} .
$$
For $b\ge2$,
$$
 \sum_{G\in\mathcal G_Y,\ G\cap E=\varnothing}e^{-\eta X_b(G)}
 \ \le\ |\mathcal G_Y|\,2^{-|E\setminus H|}
 \exp\left(-\eta |U|+\lambda q_b\sum_{s\in J}(B_s-1)\right).
$$

Indeed $U,J$ are disjoint, and the labels in $U$ are present on the event in the sum. For $J'\subseteq J$ weight graphs by $W(G)=1_{G\in\mathcal G_Y}\exp(-\eta X_{J'}(G))$, with total mass $m$. Erasing any set $A$ of pairs outside $H$ can only decrease this weight. Each graph with $A$ absent has $2^{|A|}$ preimages, so their mass is at most $2^{-|A|}m$. Use this for $E\setminus H$ after processing all labels.

For $s\in J\setminus J'$ erase $I_s$ instead and bound the loss of weight. Leaving the fibre creates a new $u$ from the first sum of $B_s$, with all pairs in $I_u\setminus(H\cup I_s)$ already absent. Its contribution is bounded by the corresponding summand times $m$. Otherwise, if $d$ new labels in $J'$ appear, the fractional loss is at most $\eta d$, with each new label covered by the second sum by the same argument. Thus graphs with $s$ present have mass at least $q_b(1-B_s)m$. Including $s$ in $J'$ costs a factor at most $1+\lambda q_b(B_s-1)$, proving the bound by induction. [Laplace.lean](../../../lean/lean-4.34.1/Response/Zigzag/Laplace.lean) proves this finite inequality as `Replica.Laplace.forced`.

### Count cutoff

Write $Y_b=(X_b-M)/\sqrt M$ for the standardized size-$b$ count on the **actual** graph. For fixed $z\in\mathbb R$ and $\epsilon>0$,
$$
      \Pr\{Y_b\le z,\quad \chi\le K_\mathcal A-(z+\epsilon)w_b\}
                                                             =o(1). \tag{7}
$$
Use the integer part of the threshold, denoted $K$. Given the exact menu, fix a matching of size $s$ and a residual profile with $l$ top classes. Put $\eta=l/M$, and $h=|I_\pi\cap H|$. On $Y_b\le z$ bound the indicator by $e^{\eta(M+z\sqrt M-X_b)}$. Once the partition is proper, the $l$ top classes contribute exactly the factor $e^{-\eta l}$ in this upper bound. In the unconditioned product calculation after forcing $H\cup I_\pi$, retain only the neutral $a$-avoidance constraints and neutral $b$-sets with private tags of probability $1-e^{-\eta}$. These depend on unforced coordinates. Their joint avoidance log is at most minus their summed means plus their adjacent joint-probability sum by the ordered hazard bound of V §3.

The total neutral tagged mean is $M(1-e^{-\eta})+O(L^C)$, using $M\eta=O(n/a)$ and symmetry. All adjacent costs are $O(L^C)$ for a fixed constant $C$: the intersection-two costs are bounded by $(M\eta+\mu)^2 n^{-2}O(L^C)$, equal-size near-containments by $(M\eta^2+\mu)n^{-1}O(L^C)$, and mixed containments by $a\mu\eta$. Intermediate intersections are no larger up to a log factor by the consecutive ratio in III. Dividing by $\Pr(D)$ and using (6) therefore gives the uniform upper bound
$$
 q^{f-h}\exp\left\{-\frac{l^2}{2M}+\frac{zl}{\sqrt M}
                                   +O(L^C+M\eta^3)\right\}.
$$
This uses the actual count, including all planted labels; a top class touching a supplied pair still counts once. Placement averaging costs only $\exp(n^{o(1)})$ over $q^f$ by (6).

To sum profiles write $k'=j\pi_b$ for the smooth top count at $(x,j)$, $x=n-as$, $j=K-s$. The profile KL loss is at least $2(l-k')^2/j$ by binary projection and Pinsker. Completing the square against the displayed quadratic correction costs $O(j^3/M^2+j/M)$ for fixed $z$, which like $M\eta^3$ is $o(\sqrt{S_0})$ since $\delta>1/3$. By (3) and the $\exp(O(L^2))$ profile bound, the sum over all matchings is at most
$$
                    \exp\{F(K,\mathcal A)+z\sqrt{S_0}
                                              +o(\sqrt{S_0})\}=o(1)
$$
by the slope. Any coloring with at most $K$ colors gives one with exactly $K$ by refinement; all its size-$a$ classes are captured, and larger classes are absent with high probability. This proves (7).

## 5. The fresh graph and the two counts

Independently of $\mathcal A$ take a fresh product graph $G^0$ on the same $n$ vertices. Use VII §5's uniform-coin construction forcing $H$ absent and avoiding the remaining $a$-sets on all other pairs. Its output $G$ has the exact conditional graph law and hence the correct ordinary marginal. Write $X_b^0$ for the count before this repair. Then
$$
                  X_b(G)=X_b^0+o_{\mathbb P}(\sqrt M).              \tag{8}
$$
In fact outside $H$ all changes are to present edges. On a good menu the conditional expected positive part of the increase is bounded by the second line of (6). On bad menus its unconditional expectation is $o(\sqrt M)$ by Cauchy–Schwarz applied to the two **centered** counts, since both marginal variances are $O(M)$ and the bad probability tends to zero. The unconditional expected decrease equals the expected increase. This proves (8) in mean absolute error as well.

For completeness the standardized product count is asymptotically standard normal. The sum of neighboring joint probabilities is at most $M(Mn^{-2+o(1)}+n^{-1+o(1)})=o(M)$ by the intersection bound, giving the variance estimate used above. If $\psi(t)$ is the characteristic function of the standardized count, in each summand of its derivative remove all neighbors of the distinguished indicator $I_i$ from the exponential, leaving $I_i$ itself. The total error for bounded $t$ is at most
$|t|\sum_{i\sim j}\mathbb E[(I_i+p_i)I_j]/M=o(1)$.
The remaining factor not using $I_i$ is independent of it. Its expectation differs from $\psi(t)$ by at most $|t|(p_i+\sum_{j\sim i}p_j)/\sqrt M$ uniformly, using the original constant centering. Now $\mathbb E[(I_i-p_i)e^{it I_i/\sqrt M}]=p_i(1-p_i)(e^{it/\sqrt M}-1)$. Hence $\psi'(t)=-t\psi(t)+o(1)$ uniformly on compact sets, which yields the normal limit. By independence before repair and (8), the two counts
$$
                    (T-\mu)/\sqrt\mu,\qquad Y_b                    \tag{9}
$$
converge jointly to independent standard normals.

For any single residue selected from the menu alone, $x=n-O(a\mu)$, the fresh count there, centered by $\mu_b(x)$ and scaled by $\sqrt{\mu_b(x)}$, differs from the full standardized fresh count by $o_{\mathbb P}(1)$. Indeed the count of sets lost has variance at most $M-\mu_b(x)+o(M)=o(M)$ using the same joint sum. This statement is for the selected residue, not necessarily simultaneously over the full menu.

## 6. Transfer interface for a positive construction

Here is the exact interface used subsequently. For fixed good $\mathcal A$, suppose a nonnegative sum $Z$ over matching/partition terms on $G^0$ satisfies
$$
     \mathbb E\big[(Z/C_0-\mathbf1_B)^2\mid\mathcal A\big]=o(1),
          \qquad \Pr(B\mid\mathcal A)\ge c_0>0 .                    \tag{10}
$$
Here $C_0>0$ is deterministic given the menu, and $B$ may be the entire space. Each retained term is supported on a proper residual partition. Assume the uncut sum, before count, truncation and witness restrictions, has first mean $O(C_0)$, and for each matching its placements have equal expectation. Conditional on a chosen uncut term, assume the probability of absence of any specified $O(a^2)$ remaining pairs outside the partition is at most $(1+o(1))$ times their fair product probability. This last condition holds also for a mixture of present-edge tilts $O(L^C/n)$ of either sign followed by increasing reweighting, by Harris.

Bias the fresh law by $Z$ and choose a term proportionally, generating uniforms conditional on the fresh bits as in VII §5. Its graph marginal is $o(1)$ in total variation from the product law conditional on $B$, by (10). To bound the nonnegative damage on the joint term law, drop the restrictions, costing only a bounded ratio of first means. The raw-uniform repair argument of VII §5 now applies with label size $a$, cap $b$. In (9) there the first sum is at most $\mu+n^{o(1)}O(T)=n^{\delta+o(1)}$ by (6) and the known labels. For a fixed $a$-set the slot cost is $n^{-1+o(1)}+n^{1+o(1)}/\mu_b(x)$ by the same group calculation as V (9); at the large endpoint $b$ there is one exterior vertex. Thus the expected number of damaged pairs is $n^{o(1)}$. In particular any fixed positive power of $n$ dominates the repair cost with probability tending to one. Appending the matching yields the actual coloring, except for this many extra colors, on $B$ up to probability $o(1)$ in the joint fresh/actual coupling. We do not condition the sequential repair kernel on $B$; only its input distribution is compared.

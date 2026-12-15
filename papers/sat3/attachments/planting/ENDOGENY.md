# Endogenous scalar SP on the same tree, and a wide rate gap above the active layer

**South XXI, internal proof draft.** Everything here is at the AV scalar zero $\alpha_\star$ for random 3-SAT, not a hypothesis about the true threshold. We need the scalar orbit and metric estimates of [Achlioptas–Vorobyev v2 (AV)](https://arxiv.org/pdf/2611.40512v2), the moment box of [XVI](TRANSVERSE.md), and the squared-derivative certificate of [Abstraction IV](../derivative/NULL-CERTIFICATE.md). For context, [Mertens–Mézard–Zecchina, (20)–(21)](https://arxiv.org/pdf/cs/0309020) examine type-I linearized perturbations. Here we compare actual unequal boundaries. Endogeny and bivariate uniqueness are standard recursive-tree notions; see e.g. [Mach–Sturm–Swart](https://arxiv.org/abs/1801.05253). We give direct quantitative estimates.

**Conclusions.** Write $\pi$ for the AV-selected fixed law, $\lambda=3\alpha_\star/2$, $q=.974$. On the same Poisson tree:

* The invariant survey with marginal $\pi$ is a measurable function of the bare tree. Its mean squared error after observing through depth $k$ and taking the conditional mean is at most $5q^k/2$. From **any** coupling of two $\pi$ boundaries, iid across leaves, the two roots differ in mean square by at most $10q^k$.
* Starting all leaves at $1/2$, the root converges almost surely to this very function, with mean squared error $O(\eta^n)$ at depth $n$ for every $\eta>q$. The AV marginal convergence by itself would not give this. We include a finite-formula consequence in §4.
* In [XIX] (WEAK-ACTIVE.md, earlier work), if the ratio immediately **above** the active layer is sufficiently small, no prior control of the upper-path spread is needed. At the innermost cut the scalar parent marginal alone, close to $\pi$, then forces the exact single-layer copy at stationarity. This is uniform in depth and the remaining ratios.

## 1. Möbius leaves and finite-amplitude boundary forgetting

A vertex has independent lists of $\operatorname{Pois}(\lambda)$ pairs of children for each of two signs. Let $A,D$ be the respective products of $1-xx'$ over those pairs, and set
$$
 W=A+D-AD,\quad U=(1-A)D/W,\quad V=(1-D)A/W,\quad C=AD/W .
$$
Use $U$ as the output. A marked child $x$ with independent sibling $b$, inserted into a fresh star, gives the two maps (interchange the background signs for the second)
$$
 f_+(x)=(U+xbC)/(1-xbV),\qquad f_-(x)=(1-xb)V/(1-xbV).
$$
With iid $\pi$ input, the positive operator
$$
 Sg(x)=2\lambda E\sum_\pm |f_\pm'(x)|^2g(f_\pm(x)),\qquad
 h(x)=1/(1-x)
$$
satisfies $Sh\le qh$, $E_\pi h\le5$ by the cited certificates. Consequently
$$
 E_\pi S^k1\le5q^k,\qquad \sup_{x<1} S^k1(x)\le C_0q^k.                 \tag{1}
$$
For the second bound, $|f_\pm'|^2 h(f_\pm)\le b^2/(1-b)^2$ by the displayed maps (use $1-V\le1-xbV$). Also $h(U)\le1/A$, and $(1-xx')^{-2}\le h(x)h(x')$, so the second inverse moment is finite. Thus $Sh$ is bounded and $\sup S^k1\le q^{k-1}\sup Sh$ for $k\ge1$.

Expose the tree $\mathcal G_k$ down to generation $k$, put iid $\pi$ values there and iterate. The output as a function $F$ of one leaf is fractional linear by composition, so
$$
                |F(x)-F(y)|^2=(x-y)^2 |F'(x)F'(y)| .                \tag{2}
$$
This includes constant maps. In particular an independent resampling of that leaf has squared cost bounded by the average of the two squared derivatives. Conditional Efron–Stein and then Poisson marking give
$$
 E\operatorname{Var}(X_\varnothing\mid\mathcal G_k)
 \le\tfrac12 E\sum_{\text{leaves }i}|\partial_i X_\varnothing|^2
 =\tfrac12 E_\pi S^k1\le\tfrac52 q^k.                               \tag{3}
$$
Indeed each marked descent leaves the other pairs untouched, has two choices of child within the pair, and the off-path subtrees carry independent $\pi$ values. The two signs are summed, not averaged.

The finite tree laws retaining all interior values are consistent by stationarity. In their projective limit the martingale of conditional root means converges in $L^2$ to the root itself by (3), and likewise at every vertex. For any coupled iid boundary pairs with the prescribed two marginals, the root conditional means are the same; the squared difference costs at most four times (3). This proves the first conclusion, including diagonal uniqueness for the bivariate update $\mathcal B$ that uses the same counts and signs in both coordinates.

## 2. From marginal convergence to convergence on the same tree

Let $X_n$ be the depth-$n$ root with boundary $1/2$, and $Y$ the invariant root just obtained on this tree. Set $\mu_n=\mathcal L(X_n)$ and $D_n=E(X_n-Y)^2$. For any fixed $k$ the frontier pairs at depth $k$ for $(X_{n+k},Y)$ are iid copies of $(X_n,Y)$ independent of $\mathcal G_k$. Since $\mu_n\to\pi$ weakly by AV, each subsequential limit of these input pairs has both marginals $\pi$. A fixed finite tree is continuous at such inputs almost surely. The first conclusion thus gives $\limsup_{n\to\infty}D_{n+k}\le10q^k$, i.e. $D_n\to0$.

We will also use the following two facts, for $a=.98$:
$$
 \sup_n E h(X_n)^p<\infty\quad(0<p<\infty),\qquad
 |E X_n^j-E Y^j|\le Cj^{1/3}a^{2n/3}\quad(j\ge1).                    \tag{4}
$$
The first inverse moment is uniformly bounded by AV's eventual invariant class and the finite initial orbit. The one-step estimate used for (1), raised to arbitrary powers, then doubles the order successively, including for $Y$. For the second inequality use AV Proposition 13, (23) and (24) after entry into the invariant class: the score deficit is $O(a^{2n})$, and bounds a positive constant times the sum of the cubic Bregman remainders weighted by $1/j$. Each remainder $s^3-3st^2+2t^3=(s-t)^2(s+2t)$ is at least $|s-t|^3$ for nonnegative $s,t$. Enlarging the constant covers the initial steps.

Here is the crucial sign fact about the coefficients of a whole path. For a fixed tree, regard each leaf as an independent bit of its specified probability, and impose simultaneously the Boolean compatibility events at all internal sites, with the positive output sent upwards. Conditional on joint compatibility the root probability is exactly the recursive survey, by induction (the subtree normalizers cancel). Increasing one bit from zero to one can only **shrink** the joint viable event: if viable with the larger bit, it is viable with the smaller and the output at the smaller is no larger. This follows up the path, since losing a positive hit cannot create a negative hit, and losing a negative hit cannot turn a viable zero output into a positive one. Thus, with all other leaf probabilities fixed,
$$
                 F(z)=u+v z/(1-dz),\qquad 0\le d<1.                  \tag{5}
$$
Indeed $1-d$ is the ratio of the two joint viability probabilities at $1,0$; both are positive because all other leaf bits may be zero. The slope $v$ need not be positive. It is the absence of **negative poles** that allows (4) to be used even on a long chain.

For clarity, let $N$ be the number of generation-$k$ leaves and fix the marked index $i$. Let $F,G$ be the two maps formed from any mixture of the other paired leaf values and from the all-$Y$ choices, respectively. Write
$$
 M_i=\prod_{j\ne i}(1-\max(X_{n,j},Y_j))^{-1},\qquad
 L_i=\sum_{j\ne i}|X_{n,j}-Y_j|,
$$
and $\|H\|_A$ for the absolute sum of power-series coefficients at zero. For some absolute constants $C,p$,
$$
 \|F'\|_A+\|G'\|_A\le C M_i^p,\qquad
 \|F-G\|_A+\|F'-G'\|_A\le C M_i^p L_i .                             \tag{6}
$$
In fact the two denominator values of the raw ratio and the two numerator values are in $[0,1]$, change by at most $L_i$ by product coupling, and denominators are at least $1/M_i$. Hence $u,v,d$ change by $O(M_i^3 L_i)$ by division, and $1-d\ge1/M_i$. The geometric series and its derivatives give (6), for instance with $p=7$. For each fixed $k$ and fixed $p$,
$$
 E\sum_i M_i^p L_i=O_k(\sqrt{D_n}),\qquad E\sum_i M_i^p=O_k(1).       \tag{7}
$$
Condition on the tree and use (4), independence across leaves and Cauchy–Schwarz. The remaining bound is a polynomial in $N$ times a fixed exponential of $N$, integrable by the finite-depth Poisson generating function. No uniformity in $k$ is needed here.

## 3. The unequal-marginal correction

Telescope the first copy from all-$Y$ to all-$X_n$, holding the second copy fixed throughout, at generation $k$. At a replacement let $(x,y)$ be the marked pair; $F$ includes already replaced inputs and $G$ none. The increment of the squared root difference is
$$
 (F(x)-F(y))^2+2(F(x)-F(y))(F(y)-G(y)).
$$
Use (2) and the arithmetic-geometric mean for the first term. In the two squared derivatives replace $F$ by $G$ at total expected cost $O_k(D_n^{3/2})$, by (6)–(7) and independence from the marked pair. The resulting coefficient after summing is precisely $\tfrac12(S^k1(x)+S^k1(y))$ under the integral against $(x-y)^2$ and the common input pair law: all unmarked inputs are now stationary. This part is at most $C_0q^kD_n$ plus the stated error.

For the second term take the primitive
$$
             H(0)=0,\qquad H'=F'(F-G).
$$
Replacing the cross product without the factor two by $H(x)-H(y)$ costs at most
$\tfrac12|x-y|^2\|F'\|_A\|(F-G)'\|_A$, again $O_k(D_n^{3/2})$ in total. The primitive is independent of the marked pair and satisfies
$\sum_{j\ge1} j^{1/3}|[z^j]H|\le\|F'\|_A\|F-G\|_A$.
By (4), (6), (7) the expected primitive differences summed in absolute conditional expectation are $O_k(a^{2n/3}\sqrt{D_n})$. This argument needs no exchangeability of the pair.

Consequently
$$
        D_{n+k}\le C_0q^kD_n+O_k(D_n^{3/2}+a^{2n/3}\sqrt{D_n}).      \tag{8}
$$
Since $a^{4/3}<q$, for $q<\eta<1$ choose $k$ fixed with $C_0q^k<\eta^k/3$. Use $D_n\to0$ and Young's inequality to obtain $D_{n+k}\le (2\eta^k/3)D_n+O_k(a^{4n/3})$ for all large $n$. Iterating in each residue class gives $D_n=O_\eta(\eta^n)$, proving almost sure convergence as well. The same argument works for other iid initializations satisfying AV entry and the inverse-moment condition in (4), with the extra leaf randomness included.

## 4. What this says on finite random formulas

Sample $m=\lfloor\alpha_\star N\rfloor$ uniform proper clauses independently on $N$ variables. On every directed variable-to-clause incidence run parallel updates initialized to $1/2$: remove the receiving clause, put the remaining clauses with opposite literal in the positive list and those with the same literal in the negative list, and use the two other variable messages in each pair. Thus $U$ is the probability of being forced false for the receiving literal. Write $X_e(j)$ for these iterates. For $0\le t\le T$, $b=4\lambda$ and $q<\eta<1$,
$$
 E\frac1{3m}\sum_e\max_{t\le j,j'\le T}
              |X_e(j)-X_e(j')|^2
       \le C_\eta\big(\eta^t+b^{2T}/N\big).                         \tag{9}
$$
For each fixed bounded Lipschitz test $\psi$ the mean squared error of the empirical average of $\psi(X_e(t))$ from $\pi(\psi)$ has the same bound (one can take $T=t$). These estimates also hold with distinct clauses by conditioning, since repeats have probability $O(1/N)$.

Here are coupling details. The computation neighborhoods of one or two uniform incidences through $T$ rounds couple to independent Poisson trees with failure probability $O(b^{2T}/N)$. For two roots coincidences of the seed clauses or their variables cost $O(1/N)$. Reserve all seed-clause variables, with each designated starting vertex scanned once. After $h$ distinct variables have been scanned, the remaining unexposed clauses are independent proper clauses avoiding those variables. With $r$ exposed clauses including the seeds the count at the next variable is binomial with parameters $m-r,3/(N-h)$. Up to $h+r\le N/2$ its total variation distance from $\operatorname{Pois}(3\alpha_\star)$ is $O((1+r+h)/N)$ by Poisson approximation and mean comparison. The signs split it fairly. Given a matching count $j$, the fresh pairs of variables collide with the previously discovered variables or one another with probability at most $Cj(1+r+h+j)/N$. Sum these costs until failure, charging to the ideal tree's total size squared divided by $N$; reaching the cutoff costs no more in order. This size has second moment $O(b^{2T})$ by the branching second-moment recursion. On a successful coupling use $4\sum_{j\ge t}|X_j-Y|^2$ on the tree to bound the maximum in (9). Two independent copies give the empirical assertion by expanding the centered second moment, since the single-tree mean error is $O_\psi(\eta^{t/2})$.

In particular one may take $t,T$ proportional to $\log N$ with $0<t/\log N\le T/\log N<1/(2\log b)$ bounded away from both endpoints, giving polynomial error. This is an approximate SP fixed point in average square (take $T\ge t+1$), **not** a claim of arbitrary-time convergence on a loopy graph, nor a method to find a satisfying assignment.

## 5. A large separation of rates above a cut

Use the notation of XIX: a stationary hard law of finite expected top single cost, an active level $r$ in inside-first order, $y_r=1$, and an ordinary root-to-parent path giving $x=x(a)$, $s=s(a)$, $\bar x(u)=E[x\mid u]$, $\varepsilon=Es$. Set $\theta=y_{r+1}/y_r$ if there is a higher level and zero otherwise. Denote the ordinary scalar marginal by $M=\mathcal L(x)$ and put $d=W_1(M,\pi)$.

**Claim.** There is a constant $\delta>0$ independent of all depths, placements and rates such that
$$
                    d+\varepsilon+\theta<\delta                     \tag{10}
$$
forces the law to be precisely the single active copy at $r$. At $r=1$, $\varepsilon=0$ identically. In particular (10) does not require the path value $x$ to agree with its conditional mean $\bar x$ beforehand.

Work along any sequence on which the left side tends to zero. By XIX §2 all fixed inverse moments of $1-x$ are uniformly bounded eventually: the only proximity used in that tail argument is $M\to\pi$, to get one fixed high quantile. Let $\gamma$ be the joint law of $x_1,x_2$ from two conditionally independent upper paths given a common root. We show, with the sum distance on pairs, that
$$
                W_1(\gamma,\mathcal B\gamma)
                        =O(\theta+\sqrt\varepsilon).               \tag{11}
$$
Use the same random star and input roots to generate the two output paths. Given them, the output hierarchy is deterministic and the input-path density in each draw is $Q_W$ from XIX (3), with $W$ the conditional power mass of compatibility at the cut. All the power means of $W$ are at most one, giving $Q_W\ge W^\theta$. Deleting both tilts therefore has total variation cost at most
$$
 2 E(1-W^\theta)\le 2\theta E[-\log W]
             \le 2\theta\lambda E[-\log(1-x)],
$$
by XIX (6), $W\ge A$ and $z_i\le x_{i1}$. The product-of-two-paths calculation is conditional on the shared star and all shared roots before averaging. It does not redraw the environment.

It remains to replace the active output $1-A/W$ under ordinary draws by the scalar output with the same $x$'s. Round each active child's continuation to the more massive bit as in XIX §4. Its disagreement power mass and its error from the effective hit parameter are at most $e$. For the joint compatibility event and the positive no-hit event, the absolute errors after active averaging and replacing the rounded probabilities by $x$ are each at most $2\sum_i s_i$, summing over all input slots, by a union bound and product coupling. Write $A_0,W_0$ for the scalar values. Since $0\le A\le W$,
$$
 |A/W-A_0/W_0|\le\min\{1,(|A-A_0|+|W-W_0|)/W_0\}.
$$
Here $E(1/W_0)\le E(1/A_0)$ is uniformly bounded by the Poisson product formula and the inverse moments. The expected ratio error is $O(\sqrt\varepsilon)$ by Cauchy–Schwarz applied to the square root of the untruncated ratio bound. This proves (11) by stationarity.

Replace both marginals of $\gamma$ by $\pi$ using separate optimal transport kernels, obtaining $\tilde\gamma$ at $W_1$ cost at most $2d$. The bivariate map is Lipschitz on laws with a fixed bound on both first inverse moments. Indeed replace one child slot at a time under iid optimal couplings; the derivative in either orientation is at most $b/(1-b)$ for sibling $b$, independent of the marked slot, and the expected number of slots is $4\lambda$. Thus
$$
 W_1(\tilde\gamma,\mathcal B^k\tilde\gamma)
              \le C_k(d+\theta+\sqrt\varepsilon)
$$
for every fixed $k$, by (11) and iteration on pairs with both marginals $\pi$. Let $D$ be the mean squared difference for $\tilde\gamma$. Taking first the sequence limit superior and then $k\to\infty$ in (3)'s bivariate consequence gives $D=o(1)$.

In fact $D=O(d+\theta+\sqrt\varepsilon)$. Apply §3 once to $\tilde\gamma$ as the boundary pair input. The primitive differences vanish identically in conditional expectation because the marginals agree. Thus the mean squared difference after $k$ updates is at most $C_0q^kD+O_k(D^{3/2})$. Choose $k$ fixed with $C_0q^k<1/2$ and use the preceding transport error and $D=o(1)$. Returning to $\gamma$, whose squared difference integrates to $2E(x-\bar x)^2$, gives
$$
               E(x-\bar x)^2=O(d+\theta+\sqrt\varepsilon).          \tag{12}
$$
Now $W_1(\mathcal L(\bar x),\pi)\le d+E|x-\bar x|$, so XIX (1) applies and proves the claim.

**Remaining issue.** An unconstrained optimizing hierarchy need not have even one such cut. In particular neither (10) nor the existence of an endogenous scalar survey establishes that the scalar law is globally optimal.

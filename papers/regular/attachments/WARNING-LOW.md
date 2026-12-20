# Warning II. The low-overlap information inequality

We prove [Warning I, (4)](WARNING-REDUCTION.md). Together with its reduction and [Marked Pairings](MARKED-PAIRINGS.md), this gives the exact sign test at every sufficiently large fixed colour number in the critical regular-degree range. The main device here is a *directional* square-root test: on a hard-to-soft pair move most of the testing power to the hard row. Product reversal keeps the entropy identity, while the low-frequency soft row can no longer save its cost by forcing the disappearance of a designated colour.

## 1. Notation and claim

Use the parameters of Warning I: $m=k-1$, $L=\log m$, $d=(2k-1)\log k-1+O(L/m)$ integer, and the planted one-star law $\pi$ there. Thus a star is a valid sequence of $d$ incoming messages, its centre is its unique missing colour or $*$ if it misses at least two, and the port output is the centre after omitting that position. A port can differ from the centre only in a hard coordinate and only when its incoming letter is the sole occurrence of an alternative colour.

Take two replicas. A label $a=(a_1,a_2)$ lies in $\mathcal C^2$ with $\mathcal C=[k]\cup\{*\}$. Call it hard if both coordinates are colours and soft otherwise. Let $s(a)$ count the stars (wildcard symbols) in it. Write $a\sim b$ for compatibility (no equal hard colour at a corresponding coordinate), $\vartheta^{(2)}=\vartheta\otimes\vartheta$ and
$$
 l_a=(1-p)^{2-s(a)},\quad
 P^0_a(b)=\mathbf1_{a\sim b}\vartheta^{(2)}_b/l_a,\qquad
 \mu_a=\vartheta^{(2)}_a l_a/q^2 .
$$
Here $\vartheta,p,q$ are as in Warning I. At a uniform port the two-replica planted edge table is $H^\circ_{ab}=\mu_a P^0_a(b)=H^\circ_{ba}$, with output $a$ and input $b$. The planted law of the two centres is denoted $\mu^0$. Every entry of $\mu,\mu^0$ lies between two absolute positive constants times $m^{-2}$, by Warning I (1)–(3) and the corresponding estimates for $d$ inputs. Each replica's wildcard frequency, at either centres or ports, is $(1+O(L/m))/(2m)$.

Let $\nu$ be a joint law of two stars with both marginals exactly $\pi$, and let its port table $H_{ab}=r_a h_a(b)$ be symmetric. Write $r^0$ for the centre law. Set
$$
 D_0=D(r^0\|\mu^0),\qquad D_1=D(r\|\mu),\qquad
 D_s=D(\nu\|\pi^{\otimes2}),\qquad
 \mathcal F=\tfrac d2D(H\|H^\circ)-D_s .
$$
We prove that for a sufficiently small **fixed** $\eta>0$, for all large $m$,
$$
 \max_{a\ {\rm hard}}r^0_a\le\eta/m,\quad \mathcal F\ge0
       \quad\Longrightarrow\quad \nu=\pi^{\otimes2}. \tag{1}
$$
All limits below are at fixed constants; in particular the implied constants in $o(1)$ estimates may depend on our fixed gauge. The interior of a simplex is never assumed.

Put
$$
 z_b=r_b/\mu_b,\qquad W_a(b)=P^0_a(b)z_b,\qquad
 e_a=\sum_b(\sqrt{h_a(b)}-\sqrt{W_a(b)})^2,\qquad
 E=\sum_a r_a e_a .
$$
The $W_a$ need not be probability vectors. Their masses are $1+O(1/m)$ uniformly, because
$$
 W_a(b)=\mathbf1_{a\sim b}\frac{q^2 r_b}{l_a l_b}. \tag{2}
$$
In particular $r_a W_a(b)$ is symmetric. For $r_a=0$ use any $h_a$ on the allowed support, for instance normalized $W_a$. The one-coordinate margins of $r$ and $\mu$ agree, as do those of $r^0$ and $\mu^0$. Also $r_a\le r^0_a$ on hard labels.

## 2. Port deviations and centre deviations

We first give three uniform estimates, with absolute constants, under (1). Put $\delta_b=r_b-\mu_b$. Then
$$
 D_1\le C(D_0+E),\qquad
 \sum_b\delta_b^2\le\frac{C}{m L}D_1,\qquad
 \sum_{b\ {\rm hard}}\delta_b^2\le\frac{C\eta}{m L}D_1 . \tag{3}
$$
In the last inequality the constant is independent of $\eta$ for sufficiently large $m$ depending on $\eta$. The two squared bounds follow from the decreasing ratio
$(u\log(u/v)-u+v)/(u-v)^2=\int_0^1(1-t)/(v+t(u-v))\,dt$,
using $v=\Theta(m^{-2})$ and $u\le C/m$ or $u\le\eta/m$.

Another useful estimate is
$$
 \left|\sum_a r_a\sum_b W_a(b)-1\right|
 \le C\left[\sum_{a\ {\rm hard}}\delta_a^2+
              m^{-1}\sum_a\delta_a^2\right]. \tag{4}
$$
The linear terms vanish by normalization of the planted table. The quadratic term is the pairing of $\delta$ with itself against the tensor square of
$J_{ij}=q\,\mathbf1_{i\sim j}/[(1-p\mathbf1_{i\ne *})(1-p\mathbf1_{j\ne *})]$.
Using zero row and column sums of $\delta$, subtract the all-ones matrix in each tensor factor. The remaining single factor equals a bounded multiple of the hard diagonal plus a matrix of entries $O(1/m)$, but more precisely it is
$$
 -\frac{q}{(1-p)^2}\operatorname{diag}(\mathbf1_{i\ne *})
       +q vv^\top,\qquad v_i=(1-p\mathbf1_{i\ne *})^{-1}-1
$$
up to matrices of the form $a\mathbf1^\top+\mathbf1 b^\top$, which also vanish in this pairing. Since $\|v\|^2=O(1/m)$, (4) follows.

To prove the first part of (3), we record the exact effect of a singleton. Let $J$ count, in a single star, the ports whose output is not the centre. At a soft centre $J=0$. At a hard one its expectation and second moment are $O(L/m)$, and $\mathbb E[J^2\mathbf1_{\{J>4\}}]=O((L/m)^3)$. For a fixed number $r$ of distinct alternative colours, the chance they all occur exactly once, given the hard centre, is at most $C_r (d/m)^r m^{-2r}$: prescribe the positions and avoid those colours elsewhere, under the law avoiding the centre and conditioned on supplying all alternatives (an event of probability $1-O(1/m)$). Sum over the colours and use the first three factorial moments. These bounds hold in each marginal of $\nu$.

At a pair of stars $\omega$, let $Q_a(\omega)$ be its fraction of ports with output $a$, and $Z_a=Q_a-\mathbf1_{\{\text{centre}=a\}}$. At most four $Z_a$ can be nonzero and $|Z_a|\le(J_1+J_2)/d$. We claim
$$
 \sum_a\left[\delta_a-(r^0_a-\mu^0_a)\right]^2
 \le \frac{C}{m d^2}D_s .\tag{5}
$$
In fact for $a\ne(*,*)$ the event $Z_a\ne0$ requires at least one prescribed hard centre colour. Its probability is $O(1/m)$ under both laws. The second moment of $Z_a$ is therefore $O(1/(m d^2))$, by clipping the two $J$'s at four and using their tails. The same holds for $a=(*,*)$ on the event at least one actual centre is soft. Factor the difference of the two laws into the difference and sum of their square roots, then use Cauchy on the support of $Z_a$; the sum of the restricted squared Hellinger distances is at most $4D_s$.

For $a=(*,*)$ with both centres hard, a nonzero value requires $J_1,J_2>0$. Under the product law the restricted second moment is $O((L/m)^2/d^2)$ by independence. On the set $\nu/\pi^{\otimes2}\le\sqrt m$ this is sufficient by the same Cauchy argument. On the complementary set $\nu$ has mass $O(D_s/L)$, by the nonnegative scalar entropy integrand. There use Cauchy under $\nu$ and the unrestricted bound $\mathbb E_\nu Z_a^2=O(L/(m d^2))$. This proves (5).

For the entropy of the port table, write
$$
 D(H\|H^\circ)=2D_1+\sum_{ab}H_{ab}\log\frac{h_a(b)}{W_a(b)}.
$$
On its positive support $h_a(b)/W_a(b)\le C/\max(r_a,r_b)$ by symmetry and (2). The scalar entropy $u\log(u/v)-u+v$ is at most $C(1+\log_+(u/v))(\sqrt u-\sqrt v)^2$. Thus, using (4), for any fixed sufficiently large integer $A$, say $A=20$,
$$
 D(H\|H^\circ)\le C D_1+C L E+O(m^{2-A} L)
$$
with the last term only if a row of mass $<m^{-A}$ exists. Indeed sum $r_a\log(C/r_a)$ over such rows and use (2) for their reference masses. If such a row exists, $D_0\ge c/m^2$: on every label the centre mass is at most twice the port mass by deterministic retention (§4 below), whereas the reference centre mass is bounded below by a constant times $m^{-2}$. Hence the tail is $o(D_0/d)$.

Finally $D_1\le C D_0+C m^2\sum_a[\delta_a-(r^0_a-\mu^0_a)]^2$. This follows entrywise from comparability of $\mu,\mu^0$: the function $F(t)=(1+t)\log(1+t)-t$ on $[-1,\infty)$ satisfies $F(u)\le C F(v)+C|u-\lambda v|^2$ for any $\lambda$ bounded above and below by fixed positive constants (split according as $|u|$ is at most twice the upper bound times $|v|$ or not, and use $F(t)\le t^2$). Apply (5) and $D_s\le(d/2)D(H\|H^\circ)$. The resulting coefficient of $D_1$ is $O(m/d)=o(1)$, and that of $E$ is $O(mL/d)=O(1)$. This proves (3).

## 3. A capped directional test

For a given pair of words, a particular soft output may occur at just one site, where a singleton is deleted. Bounding a whole-word frequency therefore does not by itself bound the corresponding conditional input frequency on a soft row. We use the complementary cap of [ER V §5](../../er/attachments/ER-BUDGET.md) to avoid such a condition. Below we invoke only the finite estimates of ER V §§5–7 and the local word calculations of [ER VI §§1–4](../../er/attachments/ER-PINS.md). They are proved there without invoking the regular-graph theorem. No Poisson-tree optimization, concentration theorem for random graphs or colourability conclusion from that argument is needed here.

Average the coupling over simultaneous permutations of the $d$ sites. This preserves both one-word laws, the centre masses, and the uniform-port table. It weakly decreases $D_s$ by convexity. Thus we may use a common incidence table $H$ in every slot. If the conclusion holds for the averaged law then $H=H^\circ$, and the original feasibility inequality gives $D_s=0$ for the original law as well.

In ER V take a single bulk type with unit weight, $j_v=d=2mL+O(L)$, no boundary vertices and no core edges. At every slot take $u=1-kp$ and $\theta=\vartheta$. All input and output fields agree by the fixed point. The quantities $(\mu_i,P^0_{i,a},W_{i,a},e_{i,a})$ become $(\mu,P^0_a,W_a,e_a)$. Each incidence sum has $d$ terms and each symmetric edge integral has weight $d/2$. In particular the price dictionary in ER V (4) is
$$
 A=D_0,\qquad B=F=0,\qquad E_{\rm ER}=dE/2,\qquad
 \mathcal D=D_0+dE/2 .
$$
Write $J_{ab}=\mathbf1_{a\sim b}q^2/(l_a l_b)$, so $W_a(b)=J_{ab}r_b$. For $W_a(b)>0$ and positive row masses the ratio $x=h_a(b)/W_a(b)=H_{ab}/(J_{ab}r_ar_b)$ is symmetric. Use ER V (15) on the four bulk cases, with $0<\kappa<1/10$ fixed:
$$
 \frac{M_a(b)}{W_a(b)}
 =
 \begin{cases}
 (1-\kappa)\sqrt{x}+\kappa(1+x)/2 & a,b\text{ hard},\\
 f_\kappa(x) & a\text{ soft},\ b\text{ hard},\\
 x/f_\kappa(x) & a\text{ hard},\ b\text{ soft},\\
 \sqrt{x} & a,b\text{ soft, before capping},
 \end{cases}
 \qquad f_\kappa(x)=1+\kappa(x-1)/(x+1).
 \tag{6}
$$
Set zero on zero $W$ and use $M=W$ on zero rows. For a soft–soft pair on positive rows, cap either entry at $P_*/m$, $P_*=L^{10}$, and increase the opposite one to preserve the product. Indeed
$$
 M_a(b)M_b(a)=J_{ab}H_{ab}=O(m^{-2})
$$
before capping, because $H_{ab}$ is bounded by the one-replica probability of the specified input and output at a uniform site. The latter is the corresponding entry of the planted one-copy edge table, hence $O(m^{-2})$. Both entries cannot exceed the cap. Finally set $M_a=W_a$ on rows with $r_a<m^{-40}$.

Put $M_a^+=\sum_b M_a(b)$ and $g_a=M_a/M_a^+$. As in ER V (16)–(17), the two opposite multipliers before the tiny-row replacement have product at least $x$ and sum at most $1+x-c_\kappa(\sqrt x-1)^2$. In the capped case activation forces $x\gtrsim P_*^2$, and the increased entry is $J_{ab}H_{ab}m/P_*\lesssim h_b(a)/P_*$ when the cut is on $a$. These facts also give $|\sqrt{M_a(b)}-\sqrt{W_a(b)}|\lesssim|\sqrt{h_a(b)}-\sqrt{W_a(b)}|$. All row masses are bounded above and below by fixed positive constants. For the lower bound use the hard targets, whose $W$ mass is $1-O(1/m)$, and the floor in the first two lines of (6). The upper bound uses $M\lesssim W+h$. The replacements cost $o(D_0)$ even after multiplying by $d$, by the tiny-row argument of §2 with exponent $40$.

For the independent reference law write
$$
 G_a(z)=\mathbb E_{\pi^{\otimes2}}\left[
 \prod_{i=1}^d\frac{P^0_{X_i}(Y_i)+z(g_{X_i}(Y_i)-P^0_{X_i}(Y_i))}
                       {P^0_{X_i}(Y_i)}
 \ \middle|\ \text{centre pair }a\right].
$$
Here $X_i,Y_i$ are the actual output and input pairs, including all changes of the output on omission. On positive actual support the test is positive. The conditional Gibbs inequality and the product rule above give
$$
 0\le\mathcal F\le
 -D_0+d\sum_a r_a\log M_a^+
       +\sum_a r^0_a\log G_a(1)+o(D_0).
$$
Only centres of positive actual mass contribute. Apply $\log z\le z-1$ and sum the two multiplier bounds with weights $J_{ab}r_ar_b$. The resulting mass term is bounded using (3)–(4), since
$d\,|\sum_a r_a\sum_b W_a(b)-1|\lesssim(\eta+1/m)(D_0+E)$.
Thus, with absolute $C$ and some $c_\kappa>0$,
$$
 0\le -(1-C\eta)D_0-c_\kappa dE
             +\sum_a r^0_a\log G_a(1)+o(\mathcal D).
 \tag{7}
$$

## 4. Verifying the inputs to the local word calculation

We give the details of the specialization to check the hypotheses of ER VI. All averages over sockets in ER V §§6–7 are now constant. No estimate for a fluctuating neighbour field is needed.

* In **every** pair of words, at most $2k$ sites change at least one output on omission. At all other sites the output equals the centre pair. Consequently
  $$(1-2k/d)r^0_a\le r_a\quad\text{for every label }a,$$
  including mixed labels and the double wildcard. For hard labels we additionally have $r_a\le r^0_a$. For a mixed label the incoming extra mass is $O(m^{-2})$, since a change in its wildcard coordinate is necessary and the expected fraction of changes in one copy is $O(m^{-2})$.
* In ER V (20)–(22) we have $S_v=m\sum\delta_b^2\lesssim(D_0+E)/L$, $b_a^2=S_v+e_a$ and $e_a^*=0$. The $b_a$ are uniformly bounded since $\max r_a=O(1/m)$ and the row masses are bounded. Use $r^0_a\le2r_a$, $e_a\le3$ and $\mu^0_a\le2r^0_a+2\operatorname{cost}(r^0_a,\mu^0_a)$ from the scalar Hellinger inequality. They give
  $$\sum r^0_a e_a\le2E,\qquad \sum(\mu^0_a+r^0_a)e_a\le6E+6D_0.$$
  In particular the soft sum of $r^0_a b_a^2$ is $O(S_v/m+E)$. These imply all bulk estimates in (22). See [the all-label estimate](WEIGHTS.md).

* On a hard source row with $r_a\ge m^{-40}$, any slot giving $a$ requires centre pair $a$. The number of occurrences of a given input letter in either word exceeds $C d/m$ with probability at most $m^{-45}$ for a sufficiently large absolute $C$, by a binomial tail divided by the one-word validity probability. Hence each input marginal of $h_a$ is at most $(C d\, r^0_a/m+d m^{-45})/(d r_a)=O(1/m)$. On a soft source row, hard targets contribute at most $(1+\kappa)W$, and for each fixed hard letter only one further mixed target is possible, capped at $P_*/m$. The tiny-row replacement also meets the required bound. Thus the hard-letter caps hold. For wildcard perturbations on soft rows the uncapped square-root differences have absolute sum $O(\sqrt{e_a/m})$ by Cauchy; increased entries add at most $C e_a/P_*$ by the activation bound. These are exactly the inputs of ER V (24)–(25); its proof by Hellinger contraction and the zero marginal sums applies directly.
* With the hard–hard threshold fixed above $\eta$, no hard–hard cell is flagged, since $r_a\le r^0_a$ there. When the mixed-cell condition ER V (26) holds, no mixed cell is flagged either by the $O(m^{-2})$ incoming bound. Otherwise count only hard–hard flags and use $D_0\gtrsim_\theta L/m$ from the single large mixed centre cell. Thus $N_v=0$ in (27) throughout. The regularity tests (28)–(29) apply, with $R_v=r$. In particular ER VI (15) on hard rows follows immediately from $r_a^0\le (1-2m/d)^{-1}r_a$. The two inequalities ER VI (18) follow deterministically from the one-copy wildcard marginal $(1+O(L/m))/(2m)$.

## 5. Local expansion and conclusion

Apply the bulk, no-parent calculation of [ER VI §§1–4](../../er/attachments/ER-PINS.md) with every socket law identical. The conditioning state is exactly the centre pair; there are no activated letters and no boundary contributions. Its expansion of the conditional product is the $G_a(z)$ above. Its linear cancellation is $\sum_a\mu^0_a G'_a(0)=0$, by the empirical port law and the normalization of each $g_a$. For regular rows the two marked factors use the squared norms of ER V (24)–(25) just checked. Further placements use the polylogarithmic hard-letter cap. The hard-row exceptions use (28) with no flag term. The mixed-cell branch uses the deterministic version of ER VI (18), so no exceptional-vertex term is required. In the order of choices given in ER VI §5, first fix the mixed threshold, then the small error for its soft-row calculation, then $\kappa$ and the hard–hard threshold, and finally $\eta$. We obtain
$$
 \sum_a r^0_a\log G_a(1)\le D_0/8+o(\mathcal D).
 \tag{8}
$$
Shrink $\eta$ so $C\eta\le1/8$ in (7). Then $0\le-3D_0/4-c_\kappa dE+o(\mathcal D)$ forces $D_0=E=0$. By (3), $D_1=0$ as well. Hence $r=\mu$ and $H=H^\circ$. As observed at the start of §3, feasibility for the original coupling now forces $\nu=\pi^{\otimes2}$. This proves (1). $\square$

**Verification scope.** The [capped criterion](CAPPED-CRITERION.md) verifies the complementary test, replacement, normalization and first-variation identities on actual planted word couplings. The [pointwise criterion](POINTWISE.md) also checks the summation, allowing separate error terms for the exceptional hard and soft rows. These intermediate implications have their own hypotheses. The [final Lean theorems](VERIFICATION.md#full-original-model-research-theorem) use a separate direct-pairing argument for the original graph model. The [proof in the paper](../regular.pdf#page=24) includes the calculation for identical sockets in Warning II §5.

### Consequence with Warning I

For each sufficiently large fixed $k$ and integer $d=(2k-1)\log k-1+O((\log k)/k)$, solve Warning I (1) in $[.4/(k-1),.6/(k-1)]$ and evaluate $\Sigma$ in (2) there. In the uniform simple regular model, through all $dn$ even, $\Sigma>0$ gives $k$-colourability whp and $\Sigma<0$ excludes it whp. Equality is impossible by the finite-difference argument of Warning I. Any solution of the stated fixed-point equation in this range works: two opposite signs would give contradictory limiting probabilities. See the [main theorem](../README.md) for the extension to all sufficiently large fixed degrees. No simultaneous growth of $k$ and $n$ is asserted.

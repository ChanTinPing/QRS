# ER V. The low-overlap budget, with the full unmarked tree retained

In the setting of [ER II](ER-LOCAL.md) and [ER IV](ER-CORES.md), we prove the global estimates needed for the low-overlap inequality, leaving local word expansions to ER VI. The tests are refinements of [Warning II](../../regular/attachments/WARNING-LOW.md). In particular the entries below are conditional on the **entire** unmarked tree, not just on a vertex degree. All constants in $\lesssim$ are independent of $m$; $\preceq$ permits an additional fixed power of $1+L$, $L=\log m$. Both permit dependence on fixed small parameters once chosen.

## 1. The integral convention and prices

Write $\int_V f$ for the expectation of a function at a random root, with the indicator that the root lies in the bulk $V$ of ER IV; similarly for the boundary $U$. An integral over edges counts each such edge once, i.e. half the expected sum over root incidences with the symmetric integrand. For oriented integrands use the expected sum at the specified endpoint; these conventions agree by reversal. The scalar $u_{v\to w}$ belongs to $[.4/m,.6/m]$ on every edge touching $V\cup U$; their degrees are $2mL+O(m)$. A bulk vertex touches at most one boundary vertex; a boundary vertex touches exactly one core vertex and otherwise only bulk vertices. Call edges $VV,VU$ internal for this note. Assume
$$
 \mathcal F\ge0,\qquad
 \max_{a\ {\rm hard}}\mathbb E r^0_a\le\eta/m .
 \tag{1}
$$
Here $\mathcal F$ is ER II (4), $r^0$ the actual conditional law of the pair of centres. A label $a=(a_1,a_2)$ is hard if both symbols are colours; otherwise it is soft. The small constant $\eta$ will be chosen later.

At incidence $i=(v,w)$ let $a$ denote the output pair from $v$, $b$ the input pair. Write $p_i=(1-u_{w\to v})/k$, $\theta_i=\vartheta_{u_{w\to v}}$, $l_{i,a}=(1-p_i)^{2-s(a)}$, where $s(a)$ counts wildcards, and $q_i=q(u_{v\to w},u_{w\to v})$. Let $i'$ denote the opposite incidence. At the two-copy reference port the probability is
$$
 H^\circ_i(a,b)=\mu_i(a)P^0_{i,a}(b),\quad
 P^0_{i,a}(b)=\mathbf1_{a\sim b}\theta_i^{\otimes2}(b)/l_{i,a},\quad
 \mu_i(a)=\theta_{i'}^{\otimes2}(a)l_{i,a}/q_i^2 ,
 \tag{2}
$$
where compatibility is coordinatewise. The actual table is $H_i(a,b)=r_i(a)h_{i,a}(b)$; in the opposite orientation both tables transpose. Write $\mu^0$ for the product centre law at $v$. All $\mu_i(a),\mu^0(a)$ are comparable to $m^{-2}$ on these vertices, by (2) and ER I (9) at $2mL+O(m)$ with inputs in band. Define
$$
 \begin{gathered}
 \delta_i=r_i-\mu_i,\quad \delta^0=r^0-\mu^0,\qquad \xi_i=\delta_i-\delta^0,\\
 W_{i,a}(b)=P^0_{i,a}(b)r_{i'}(b)/\mu_{i'}(b),\quad
 e_{i,a}=\sum_b(\sqrt{h_{i,a}(b)}-\sqrt{W_{i,a}(b)})^2,\quad
 e_i=\sum_a r_i(a)e_{i,a}.
 \end{gathered}
$$
On zero rows use normalized $W$ for $h$. We have
$$
 r_i(a)W_{i,a}(b)=J_i(a,b)r_i(a)r_{i'}(b),\qquad
 J_i(a,b)=\frac{\mathbf1_{a\sim b} q_i^2}{l_{i,a}l_{i',b}} .
 \tag{3}
$$
Thus $e_i=e_{i'}$, each $W$ has mass $1+O(1/m)$ and its one-letter marginals are bounded by $C/m$ by the fixed single-copy laws. All the $\delta$ tables have zero row and column sums. Write $D_i=D(r_i\|\mu_i)$, $D_0=D(r^0\|\mu^0)$ locally, and keep $I_v,I_e$ of ER IV. Set
$$
 \begin{split}
 A&=\int_V D_0,\qquad B=\int_U I_{\text{edge into the core}},\\
 E&=\int_{VV}e_i,\qquad F=\int_{VU}e_i,\qquad
 \tau=m^{-1.1},\quad \lambda=m^{-.7},\\
 \mathcal D&= A+\tau B+E+\lambda F .
 \end{split} \tag{4}
$$
There is an important auxiliary price $K=\int_V K_v+\int_U K_v$. On $V$ subtract from $I_v$ the information $D_{j'}$ of the input pair on its unique edge $j$ to $U$ if present; otherwise subtract nothing. On $U$ subtract from $I_v$ the full $I_e$ of its core edge. Thus $K_v\ge0$ by projection. We will prove
$$
 K\preceq m^{1.1}\mathcal D,\qquad
 \int_U I_v\le B+K .
 \tag{5}
$$

## 2. Measuring port changes after subtracting the exceptional input

By decreasing scalar divergence per squared deviation, with reference masses of order $m^{-2}$ and actual masses at most $C/m$,
$$
 \|\delta_i\|_2^2\lesssim D_i/(mL),\qquad
 \|\delta^0\|_2^2\lesssim D_0/(mL).
 \tag{6}
$$
We use Euclidean norm on tables; a hard subscript restricts to the colour–colour block. The comparison
$$
 D_i\lesssim D_0+m^2\|\xi_i\|_2^2
 \tag{7}
$$
holds entrywise, by comparing the actual deviations. Indeed for $f(z)=(1+z)\log(1+z)-z$ on $z\ge-1$ and a positive bounded ratio $b$ bounded away from zero, $f(x)\lesssim f(y)+(x-by)^2$: if $|x|>2b|y|$ use $f(x)\le x^2$, otherwise compare on bounded intervals and at positive infinity.

For $v\in V$ write $D_*=D_{j'}$ if it has a boundary input, zero otherwise. We claim
$$
 \begin{aligned}
 \sum_i\|\xi_i\|^2&\lesssim (m^2 L)^{-1}K_v+(d/m^5)D_*,\\
 \sum_i\|(\xi_i)_{\rm hard}\|^2&\lesssim m^{-3}K_v+(d/m^6)D_* .
 \end{aligned} \tag{8}
$$
Here and below sums at $v\in V$ include its possible boundary incidence.

Let $P$ be the product reference on the two words; let $P^*$ replace just the marginal of the input pair at $j$ by its actual one, leaving the conditional law unchanged. Without $j$ use $P^*=P$. Then $D(\nu_v\|P^*)=K_v$, and both single laws under $P^*$ are unchanged. At a word pair define $Z_{i,a}=\mathbf1_{\{X_i=a\}}-\mathbf1_{\{C=a\}}$, using the pair of outputs and the pair of centres. A change in one replica occurs only at a singleton colour of a hard centre. Let $J$ count changes in one replica. For any fixed $r$,
$$
 \mathbb E(J)_r\le C_r(L/m)^r,\qquad
 \Pr(\text{change at }i)\le C/m^2 .
$$
Indeed given a hard centre, condition inputs to avoid it; the all-hit event costs a bounded factor. Prescribing $r$ singleton colours and their positions and avoiding them elsewhere gives the factorial estimate since each prescribed colour is avoided with probability $O(m^{-2})$. At a fixed position expose its input first. The one-position bound and the bound $C/m$ for any centre symbol remain true given one specified input letter (including this position): the other positions still have the same avoidance estimates, and the probability of validity is comparable to $1/m$ uniformly. For a prescribed hard centre **and** change there the bound is $C/m^3$. For a soft centre the $C/m$ bound uses the two-miss probability before conditioning, as in ER I.

For the contribution of $P^*-P$ to the expectations of the $Z_{i,a}$, condition on that specified input pair. The sum of absolute entries at any $i$ is $O(m^{-2})$ under this conditioning and each hard cell is $O(m^{-4})$ by conditional independence. Each remaining cell is $O(m^{-3})$: if a change occurs, the other replica must have a specified output or centre symbol of conditional probability $O(1/m)$, independently. Hence the Euclidean squared bounds are $O(m^{-5})$ overall and $O(m^{-6})$ on the hard block. Multiply by $O(D_*)$ by Pinsker and sum over $i$.

For $\nu_v-P^*$ use the following Gram observation. For nonnegative measure $R$, the matrix $\int ZZ^\top\,dR$ has operator norm at most
$\max_{i,a}\int |Z_{i,a}|\,2(J_1+J_2)\,dR$,
by absolute row sums. Clipping $J_1,J_2$ at ten costs $o(m^{-5})$ under either measure by the factorial estimates. Thus under either measure the norm is $O(m^{-2})$, and $O(m^{-3})$ on the hard block since a change to or from that cell requires a specified hard centre and change. Under $P^*$ the **full** bound improves to $O(m^{-3})$ as well: condition on the distinguished input pair; besides a change in one replica a specified centre or output in the other is required, of probability $O(1/m)$ independently. On $\nu_v/P^*\le\sqrt m$ the squared norm of the expectation difference is therefore $O(m^{-5/2}K_v)$ by factoring the square-root difference and using the Gram bound for the sum of the laws. On the complementary set both masses total $O(K_v/L)$ by the scalar entropy integrand; ordinary Cauchy with the unrestricted Gram bound gives $O(K_v/(m^2 L))$. For the hard block the unrestricted Hellinger argument suffices. This proves (8).

## 3. Closing the auxiliary estimate

On an internal edge use $i$ at a bulk endpoint. The entropy identity and a bound are
$$
 \begin{split}
 I_e&=D_i+D_{i'}+\sum_{a,b} H_i(a,b)\log\frac{h_{i,a}(b)}{W_{i,a}(b)},\\
 I_e-D_i-D_{i'}&\le C L e_i+
          |\langle\delta_i,J_i\delta_{i'}\rangle|+O(m^{-30})D_0(v).
 \end{split} \tag{9}
$$
Indeed the total mass of $r_i W_i$ is $1+\langle\delta_i,J_i\delta_{i'}\rangle$; the two linear terms vanish by the reference margins. Use
$z\log z-z+1\lesssim(1+\log_+ z)(\sqrt z-1)^2$
with $z=h/W\le C/r_i(a)$ on actual support by (3). Rows $r_i(a)<m^{-40}$ cost at most $O(m^{-38} L)$ altogether by summing $r_i(a)\log(C/r_i(a))$ and their reference masses. If there is such a row, $D_0(v)\gtrsim m^{-2}$: the centre mass of a label exceeds its port mass by at most $C/m^3$, since a loss requires a specified hard centre colour and a change. The double wildcard loses nothing.

On zero-margin tables the pairing in (9) satisfies
$$
 \left|\langle\delta_i,J_i\delta_{i'}\rangle-
           \langle(\delta_i)_{\rm hard},(\delta_{i'})_{\rm hard}\rangle\right|
 \lesssim m^{-1}\|\delta_i\|\|\delta_{i'}\|.
 \tag{10}
$$
Indeed each single-letter tensor factor, modulo terms constant in a row or column, is a negative multiple $1+O(1/m)$ of the hard diagonal plus $q_i v_i v_{i'}^\top$ with
$v_i(t)=(1-p_i\mathbf1_{t\ne *})^{-1}-1$, of squared norm $O(1/m)$. This is direct expansion of (3).

By ER IV and (1),
$$
 K+\tau B\le \int_{VV}I_e+\int_{VU}(I_e-D_{i'}),
 \qquad i'\ \text{at }U\text{ on the second integral}.
$$
In (9) the unremoved $D_i$ prices are all at $V$. Summing (7)–(8) gives
$$
 \int_V\sum_i D_i\lesssim
 d A+K/L+(d/m^3)\int_V D_* .
 \tag{11}
$$
Here $\int_V D_*\le C d\int_U I_v\le C d(B+K)$ so the final term is $O(d^2/m^3)(B+K)=o(1)(B+K)$.

For the pairings in (9) use (6), (10), first with the ordinary quadratic bound on $VV$, and on $VU$ with $\epsilon\|\delta_{i'}\|^2+C_\epsilon\|\delta_i\|^2$ where $i'$ lies at $U$. Since $\int_U\sum_{i'}\|\delta_{i'}\|^2\lesssim B+K$ by (6) and degree size, choose $\epsilon$ small and then $m$ large. Absorbing the $K$ terms in (11) proves
$$
 K\lesssim d A+L(E+F)+ B .
$$
This gives (5). Useful consequences are
$$
 \begin{array}{ll}
 \displaystyle\int_V\sum_i\|\xi_i\|^2\preceq m^{-.9}\mathcal D,&
 \displaystyle\int_V\sum_i\|(\xi_i)_{\rm hard}\|^2\preceq m^{-1.9}\mathcal D,\\
 \displaystyle\int_V\sum_i\|\delta_i\|^2\preceq\mathcal D,&
 \displaystyle\int_U\sum_{i\ \rm internal}\|\delta_i\|^2\preceq m^{1.1}\mathcal D .
 \end{array}\tag{12}
$$
In particular the sum in the lower left restricted to $i$ going to $U$ is $\preceq m^{-.9}\mathcal D$ since there is at most one such incidence per $v$.

## 4. Averaging a tree-dependent field without imposing pointwise low overlap

For two finite-dimensional vector fields $f,g$ of the **whole unmarked ordered tree** rooted at a vertex, square-integrable and supported on degrees $\le2d$, we have
$$
 \left|\mathbb E\sum_{w\sim v}\langle f(T_v),g(T_w)\rangle
      -d\langle\mathbb E f,\mathbb E g\rangle\right|
   \le C\sqrt d\,\|f\|_{L^2}\|g\|_{L^2}.
 \tag{13}
$$
See [Alternating reveals across one edge](REVEALS.md) for a direct proof, with $C=2\sqrt2+3$ for $d\ge1$. Reveal one extra layer of the two half-trees in turn. At each reveal the change on the opposite side is a single-branch increment. At the root these increments are orthogonal across sockets and rounds, so summing them costs no degree factor. This proves (13) independently of any graph event under the planted law. In particular conditional distributions in a joint local limit define such fields: re-rooting the conditional laws is consistent almost surely by disintegration of the directed-edge reversal identity.

We claim
$$
 \int_{VV,VU}\langle\delta_i,J_i\delta_{i'}\rangle
       \ \le\ C\eta A+o(\mathcal D).
 \tag{14}
$$
For $VV$, (10) and (12) allow replacement by the hard-block dot product of the two centre deviations at cost $o(\mathcal D)$ by Cauchy. Apply (13) with the field $\mathbf1_V(\delta^0)_{\rm hard}$. The fluctuation is $O(\sqrt d/(mL))A$ by (6). For the mean table, compare the two subprobabilities $\mathbb E[\mathbf1_V r^0]$ and $\mathbb E[\mathbf1_V\mu^0]$: the sum of their scalar divergences is at most $A$ by convexity, the reference entries are $O(m^{-2})$ and the hard actual entries at most $\eta/m$. Consequently its hard squared norm of the difference is at most $C\eta A/(mL)$ by the same decreasing ratio as (6), with $C$ independent of small fixed $\eta$ for sufficiently large $m$.

For $VU$ first discard the error in (10) and replace the bulk hard block by its centre deviation. This costs $o(\mathcal D)$ by (12), since the relevant powers are $-1+(-.9+1.1)/2$ and $(-1.9+1.1)/2$. For the remaining cross term, on the bulk end use the entropy test against the boundary deviation $z=(\delta_{i'})_{\rm hard}$ extended by zero. Coordinatewise $|z|\lesssim1/m$, so for each fixed $\epsilon>0$,
$$
 \langle\delta^0,z\rangle\le\epsilon D_0+C_\epsilon m^{-2}\|z\|^2 .
$$
This follows by the exponential test $z/\epsilon$ and the reference cell masses. There is at most one charge at each bulk vertex; (12) makes the second term $o(\mathcal D)$. Send $\epsilon$ to zero. This proves (14).

## 5. The test and its global budget

Choose a fixed small $\kappa>0$ and put $f_\rho(x)=1+\rho(x-1)/(x+1)$, with $\rho=\kappa$ or $\lambda$. At each internal incidence write $x=h/W$ on positive $W$; $(a,b)$ will always indicate the row and target at that incidence. Define $M_{i,a}(b)$ by its multiplier on $W$:
$$
 \begin{array}{c|c}
 \text{case}&M/W\\ \hline
 VV,\ a,b\text{ hard}&(1-\kappa)\sqrt x+\kappa(1+x)/2\\
 VV,\ a\text{ soft}, b\text{ hard}&f_\kappa(x)\\
 VV,\ a\text{ hard}, b\text{ soft}&x/f_\kappa(x)\\
 VV,\ a,b\text{ soft}&\sqrt x\quad\text{before capping}\\
 VU,\ \text{source in }U&f_\lambda(x)\\
 VU,\ \text{source in }V&x/f_\lambda(x).
 \end{array} \tag{15}
$$
Set $M=0$ on zero $W$. A row of zero actual mass may always be set to $W$. In the soft–soft case on positive rows, cap either entry $M$ at $P_*/m$, $P_*=L^{10}$, increasing its opposite entry to keep their product fixed. This is possible: the original product is $J_i(a,b)H_i(a,b)\le C/m^2$ since either single-copy port state has such a probability bound. Thus at most one cap is needed. Finally on any $VV$ row with $r_i(a)<m^{-40}$ replace its test by $M=W$. Put $M^+_{i,a}=\sum_b M_{i,a}(b)$ and $g_{i,a}=M_{i,a}/M^+_{i,a}$. All row masses are bounded above and below by positive constants. On the first line the $\kappa W/2$ part on hard targets suffices; on soft rows use the hard-target part. On $VU$ use the bounded factors relative to $W$ or to $h$. The upper bound follows from $M\lesssim W+h$ also after the cap, as checked next.

At an edge the two values of $x$ agree by (3). The two multipliers have product at least $x$ and their sum is at most
$$
 1+x-c\rho(\sqrt x-1)^2 ,
 \tag{16}
$$
where $\rho=\kappa$ for $VV$ and $\lambda$ otherwise. For the complementary pair this follows from
$1+x-f_\rho(x)-x/f_\rho(x)=\rho(x-1)^2[1-\rho/(x+1)]/[(x+1)f_\rho(x)]$.
For the two symmetric choices use arithmetic versus geometric means. For the cap, activation implies $x\ge c P_*^2$ as $W\le C/m$. The increased opposite entry equals $J H m/P_*$, at most $C h_{\rm opposite}/P_*$ by $r_{\rm opposite}\le C/m$. Therefore the sum of multipliers is at most $2\sqrt x+C x/P_*$, giving (16) as well. In particular entrywise
$$
 |\sqrt M-\sqrt W|\le C|\sqrt h-\sqrt W|
 \tag{17}
$$
including the capped and replaced cases. Tiny-row replacements incur total errors $o(A)$ after integration in both the expected log multipliers and the row masses: apply the tiny-row estimate in (9) to the removed upper log factors $\le C+\log(1+x)$ and to the bounded masses. Only positive actual support needs a logarithm.

At a bulk vertex condition the product star law on the centre pair; at a boundary vertex condition it instead on the entire pair of ports into the core. Denote the conditioning label by $p$, its actual law by $\sigma_v$, its reference law by $\sigma_v^\circ$, and set
$$
 G_{v,p}
 =\mathbb E_{\pi_v^{\otimes2}}\left[
   \prod_{i\ {\rm internal}}\frac{g_{i,X_i}(Y_i)}{P^0_{i,X_i}(Y_i)}
                    \ \middle|\ p\right].
 \tag{18}
$$
The Gibbs inequality, (1), and ER IV (1) give
$$
 0\le -A-\tau B+
      \int_{V\cup U}\sum_{i\ {\rm internal},a} r_i(a)\log M^+_{i,a}
       +\int_{V\cup U}\sum_p\sigma_v(p)\log G_{v,p}
       +o(A).
$$
Indeed the unnormalized log test $\log(M/P^0)$ summed over both ends has expectation at least $I_e$ by (3) and the product rule in (15). The conditioning costs $A$ on $V$ and $B$ on $U$, of which only $(1-\tau)B$ is needed for the core edges after ER IV. Use $\log z\le z-1$, then (16) weighted by $r_i W_i$ and summed over the two ends. The mass contribution is bounded by (14) minus $c_\kappa E+c\lambda F$. We obtain
$$
 0\le -(1-C\eta)A-\tau B-c_\kappa E-c\lambda F
          +\int_{V\cup U}\sum_p \sigma_v(p)\log G_{v,p}
          +o(\mathcal D).
 \tag{19}
$$
The coefficient $C$ of $\eta$ is absolute. The $VU$ orientation in (15) makes the interior tests at a boundary vertex very close to $W$ at the price of the smaller gain $\lambda F$.

## 6. Aggregated sizes needed for the word expansions

In the rest of this note let $j_v$ be the number of internal sockets, so $j_v=2mL+O(m)$. An overline denotes their uniform average, inserting zeros when a subcollection is specified. Define
$$
 S_v=m\left(\overline{\|\delta_{i'}\|}\right)^2.
$$
Do not confuse this local squared size with the exponent $S(d)$. By (12), using the single possible boundary neighbour separately on $V$,
$$
 \int_V S_v\preceq m^{.1}\mathcal D,\qquad
 \int_U S_v\preceq m^{-.9}\mathcal D.
 \tag{20}
$$
In fact the bulk–bulk part costs $Cm/d$ times the squared table sum, the special neighbour costs $Cm/d^2$ times the opposite sum on $U$, and at $U$ one uses the $Cm/d$ bound on the special subset of incidences at $V$.

For $v\in V$ put $e_a^{\rm av}=\overline{\mathbf1_{VV}e_{i,a}}$, $e^*_a=e_{j,a}$ for the special incidence $j$ to $U$ (zero if absent). For $v\in U$ put $e_a^{\rm av}=\overline{e_{i,a}}$. Use the row size
$$
 b_a^2=
 \begin{cases}
 S_v+ e_a^{\rm av}+(m/j_v^2)e^*_a,&v\in V,\\
 S_v+\lambda^2 e_a^{\rm av},&v\in U.
 \end{cases}
 \tag{21}
$$
These are uniformly bounded, by (6) or the marginal caps. The following estimates apply on $V$:
$$
 \begin{array}{ll}
 \displaystyle\int_V\sum_a(\mu^0_a+r^0_a)b_a^2
       \preceq m^{.1}\mathcal D,&
 \displaystyle\int_V\sum_{a\ {\rm soft}}r^0_a b_a^2
       \preceq m^{-.3}\mathcal D,\\
 \displaystyle\int_V\sum_a(\mu^0_a+r^0_a)e_a^{\rm av}
       \lesssim A+E/d,&
 \displaystyle\int_V\sum_a(\mu^0_a+r^0_a)e_a^*
       \lesssim A+F .
 \end{array}\tag{22}
$$
Indeed $\mu^0_a\lesssim r_i(a)$ unless $r_i(a)<c_0/m^2$ for a sufficiently small fixed $c_0$, in which case that cell costs $\Omega(m^{-2})$ in $D_0$ since $r^0_a\le r_i(a)+C/m^3$. Moreover for any incidence $\sum_a r^0_a e_{i,a}\lesssim e_i+D_0/m$: in the small cells use the same loss bound for the extra mass. Thus in the soft sum the $S_v$ term gets an extra $O(1/m)$ factor, the average error costs $O(E/d+A/m)$, and the special error $O(m(F+A/m)/d^2)$. These give (22).

At $U$ write $p=(x,y)$ with $x$ the output pair toward the core. Its distribution $\rho$ under either $\sigma_v$ or $\sigma_v^\circ$ has each single marginal bounded by $C/m$. Then
$$
 \int_U\sum_a(\mu^0_a+\rho_a)b_a^2\preceq m^{-.3}\mathcal D .
 \tag{23}
$$
The same estimate holds if $\rho$ is replaced by any subprobability with all entries bounded by $C/m^2$. Indeed $\rho_a\lesssim\mu^0_a$ except for cells charged by the divergence of $\rho$ from its product reference, at most the core-edge $I_e$. Compare $\mu^0$ to each internal $r_i$ as for (22), with $D_0\le I_v$. The integrated average error with these weights is at most $C(F/d+B+K)$; multiply by $\lambda^2$ and apply (20).

## 7. Row norms and the list of exceptions

Let $v_{i,a}=g_{i,a}-P^0_{i,a}$; superscripts $(1),(2)$ indicate signed one-coordinate marginals. For each fixed row $a$,
$$
 m\Big[
  \sum_{t,u\in[k]}(\overline{|v_{i,a}(t,u)|})^2+
  \sum_{r=1,2}\sum_{t\in[k]}(\overline{|v^{(r)}_{i,a}(t)|})^2
 \Big]\le C L^{10} b_a^2 .
 \tag{24}
$$
The averaged $g$ marginal of every **hard** letter is at most $C L^{10}/m$, including on masked rows. For wildcard marginals and individual cells involving wildcards, the averaged absolute perturbation is bounded by
$$
 \begin{cases}
 C\big(b_a/\sqrt m+e_a^{\rm av}/P_*+\sqrt{e_a^*}/j_v\big),&v\in V,\\
 C b_a/\sqrt m,&v\in U .
 \end{cases}\tag{25}
$$
The absolute joint mass perturbation averaged over sockets is at most $C(1+L)^6\sqrt m\, b_a$, by (24) and Cauchy on hard cells, using row sums to recover the mixed cells, and (25).

Here is the verification. First compare normalized $W$ with $P^0$. Before normalization their difference is the restriction of $J_i(a,\cdot)\delta_{i'}$ to allowed labels, using (3) in the sense $W=J_i(a,\cdot)r_{i'}$. A first marginal difference at letter $t$ is bounded by
$C(|\delta_{i'}(t,a_2)|\mathbf1_{\{a_2\ne *\}}+m^{-1}|\delta_{i'}(t,*)|)$
by zero row sums, and similarly for the second. The normalizing difference is bounded by $C\|\delta_{i'}\|$ by applying both zero sums (the two exclusions each remove at most one hard letter, and $1/l$ differs on the wildcard symbol by $O(1/m)$). This gives the $S_v$ part of (24)–(25) by averaging with the Euclidean triangle inequality.

On $V$'s $VV$ sockets the squared Hellinger cost of changing normalized $W$ to $g$ is $O(e_{i,a})$ by (17) and bounded masses. On hard source rows the averaged marginals of $M$, including wildcard targets, are $O(1/m)$. To see the only nontrivial part, control the $h$ terms on the unreplaced rows. If $r^0_a<m^{-40}$ there are none since $r_i(a)\le r^0_a$ for a hard pair. Otherwise, except at $O(1)$ sockets we have $r_i(a)\ge r^0_a/2$: conditional on the hard centre pair the expected total number of changed outputs is bounded by a constant, using the factorial tail of §2 at order $100$ before dividing by $r^0_a$. At the other sockets where the ratio is good use that the expected number of any specified letter in one word conditional on the centre pair is at most $C d/m$. The unconditional tail beyond $C d/(2m)$ is $\le m^{-45}$ by the independent binomial bound before dividing by validity probability, for large enough $C$; use the fixed single laws and divide by $r^0_a$. These facts prove the assertion by summing the conditional frequencies and bounding the exceptional $O(1)$ sockets by one each. On soft source rows the hard-target part is bounded by $C W$ and, at each specified hard letter, only one further mixed target can contribute, at most $P_*/m$ by the cap. This proves the hard-letter marginal bounds. Averaging the factorization into square-root sums and differences and applying Cauchy over sockets (also marginalizing before this step) yields the $e_a^{\rm av}$ part of (24).

For soft rows at wildcard targets, before capping, the sum of absolute differences from $W$ on those cells is at most $C\sqrt{e_{i,a}/m}$ by Cauchy with their $W$ mass $O(1/m)$. A downward cap moves a value toward $W$. The increased entries at the other end have total at most $C e_{i,a}/P_*$ since activation implies $x\ge cP_*^2$ and the increased entry is $\le C h/P_*$. Normalizing contributes $O(\sqrt{e_{i,a}}/m)$ when applied to the original $W$ mass. On hard source rows the earlier averaged marginal bound already gives the required wildcard estimate. A special $VU$ socket on $V$ may have arbitrary marginals under $h$, but its absolute difference from normalized $W$ under the test is $O(\sqrt{e_a^*})$ in total variation. This fits (24)–(25) and adds at most $1/j_v$ to each hard marginal. Finally on $U$, $M/W=f_\lambda(x)$ is within $\lambda$ of one and has square-root perturbation bounded by $C\lambda|\sqrt h-\sqrt W|$, so ordinary $O(1/m)$ marginal bounds and the improved estimates in (21) apply directly.

Fix $\varepsilon=10^{-6}$. Say the row is regular when its **averaged** $g$ has all compatible hard marginals at least $(1-\varepsilon)/m$ and hard–hard cells at most $\varepsilon/(1000m)$. This then holds along the segment from $P^0$ to $g$. We record the precise exceptions used below. At a vertex write
$$
 R_v(t,u)=\overline{r_{i'}(t,u)} .
$$
Choose a fixed $\theta>0$ much smaller than $\varepsilon/1000$. Let $N_v$ count its hard–hard cells exceeding $\theta/m$. We may also count mixed cells exceeding $\theta/m$ when
$$
 \max_{\text{mixed }a}\mathbb E[\mathbf1_V r^0_a]\le \theta/(10m).
 \tag{26}
$$
Take $\eta<\theta/10$. Then
$$
 \int_V N_v\preceq m^{.1}\mathcal D,\qquad
 \int_U N_v\lesssim A/L^2+o(\mathcal D/L).
 \tag{27}
$$
For the bulk, drop the single possible boundary neighbour at cost $O(1/(dm))$ per cell and the reference masses $O(m^{-2})$. By (13) and duality into $L^2(V)$,
$$
 \int_V\left\|\sum_{w\sim v}\mathbf1_V(w)\delta^0(w)
             -d\,\mathbb E[\mathbf1_V\delta^0]\right\|^2
 \lesssim d\, A/(m L).
$$
Divide by $j_v^2$, use $d/j_v=1+O(1/L)$, and apply the squared threshold bound $C m^2$ times this fluctuation. The incidence errors contribute $\lesssim (m^2/d)\int_V\sum_i\|\xi_i\|^2$ by Cauchy. This proves the first bound. For $U$ the possible sources are distinct bulk vertices globally in the incidence integral. Each counted cell requires a positive constant fraction of the $j_v$ neighbours to have that port cell at least $\theta/(2m)$, since all cells are $O(1/m)$. Its bulk centre cell is then at least $\theta/(3m)$: for mixed entries the extra mass is at most $O(1/m^2)$ from a change at the socket. Each such cell costs $\Omega_\theta(L/m)$ in scalar centre divergence. Summing proves the second bound, in fact $O_\theta(A/L^2)$ alone.

An unflagged boundary vertex has **all** rows regular, counting only hard–hard flags. Indeed on $U$ the test is within $1+O(\lambda)$ of normalized $W$, whose hard marginals lose at most one opposite hard cell on restriction; its compatible joint entries are $(1+O(1/m))r_{i'}(t,u)$. On $V$ the same reasoning with (17) shows a hard row at $N_v=0$ is regular whenever $e_a^{\rm av}\le c_*/m$ for sufficiently small fixed $c_*$: for a single hard marginal or joint entry use the averaged $O(1/m)$ hard-source bound above to get squared change $\le C e_a^{\rm av}/m$ and ignore the one $1/j_v$ error. More generally the number of compatible hard marginals below $.9/m$ on a hard row is bounded by
$$
 C m e_a^{\rm av} + C N_v(a),
 \tag{28}
$$
where $N_v(a)$ counts the flagged hard cells sharing the opposite fixed coordinate of $a$ in either projection. This follows by the same summed squared change bound on hard source rows. In particular $\sum_{a\ {\rm hard}} r^0_a N_v(a)\lesssim N_v/m$ by the one-letter margins.

For a soft row at $V$, $M$ at hard targets differs from $W$ by at most the factor $1\pm\kappa$, and the soft-target mass is $O(m^{-1/2}+1/P_*)$ by the cap estimates. Hence for any fixed $\gamma>0$, choosing $\kappa$ and the **hard–hard** flag cutoff sufficiently small gives, in the absence of hard–hard flags, for compatible letters
$$
 m\bar g_a^{(1)}(t)\ge1-\gamma-mR_v(t,*),\qquad
 m\bar g_a^{(2)}(u)\ge1-\gamma-mR_v(*,u),\qquad
 m\bar g_a(t,u)\le\gamma .
 \tag{29}
$$
The special socket only changes either side by $O(m/j_v)=o(1)$. Consequently if (26) holds, every soft row with no flags is regular. If (26) fails we still have
$$
 A\ge c_\theta L/m
 \tag{30}
$$
by the scalar divergence comparison for the mean as in §4, and can use (29) separately. In that case choose $\gamma$ arbitrarily small compared to the fixed **mixed** threshold $\theta$ and then reduce the hard–hard flag threshold independently, followed by $\eta$. The estimates (27)–(28) allow separate fixed thresholds with constants depending on them. Even with flags, the number of soft-row hard marginals below $.9/m$ is $O(N_v+1)$, since total mixed-target mass in $R_v$ is $O(1/m)$, and the retained hard targets give the lower bound just used except for the excluded flagged cells. On $U$ the same count for any row is $O(N_v)$, with no mixed term needed since all targets use the small perturbation in (15).

This finishes the global estimates. The remaining step in (19) is to bound the averaged logarithm of (18), not the logarithm of a separately averaged word law.

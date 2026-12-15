# ER VI. Heterogeneous singleton expansions and the low-overlap inequality

We complete [ER V](ER-BUDGET.md), using its notation, inequalities and integral convention. The argument is conditional on the full unmarked tree throughout. The last section states exactly how the resulting information inequality combines with ER I–IV. We use $O(\cdot)$ with constants allowed to depend on fixed gauges, and $\preceq$ as in ER V for additional fixed powers of $1+L$.

## 1. Word expansion, including a designated parent

Use the segment $g_{i,a}(z)=P^0_{i,a}+z v_{i,a}$, $0\le z\le1$, at internal sockets. Write $G_p(z)$ for (18) of ER V at a fixed vertex, with $p$ the conditioning state. Thus $G_p(0)=1$. At each vertex separately,
$$
 \sum_p \sigma_v^\circ(p)G_p'(0)=0:
 \tag{1}
$$
on removing the conditioning, a differentiated socket contributes $\sum_a\mu_i(a)\sum_b v_{i,a}(b)=0$. This uses the true planted port law, not an estimate of the frequency of singletons.

In the bulk $V$, $p=a$ is the centre pair. Before imposing the centre event, use independent internal inputs in each replica, conditioned to avoid the specified centre colour on a hard coordinate. Each hard coordinate must supply all other colours, and each soft one must miss at least two colours. These events have probabilities $1-O(1/m)$ and $\Theta(m^{-2})$, respectively, by ER I or direct factorial moments.

On $U$, $p=(x,y)$ is the pair of outputs to and inputs from the core. By ER IV §2 the internal inputs are conditioned on having centre $x$ **before putting back $y$**. Split into the following possibilities separately in each coordinate:
* If $x$ is hard, the full centre is $a=x$. The internal inputs must avoid $a$ and supply all alternatives. A singleton in them switches an output to $*$ only when its letter differs from $y$.
* If $x=*$ and the full centre remains $*$, the internal inputs must miss at least two colours outside the possible hard letter $y$.
* Otherwise $x=*$, $y$ is hard, and the full centre is a hard $a\ne y$. The internal inputs miss exactly $\{a,y\}$. Use the product law avoiding $a$, impose the extra **specified absence** of $y$, and require every other alternative. A position of this last kind will be called an activated coordinate.

The last possibility cannot be dropped. If a subset of $j$ coordinates is activated, sum over their $a$ values, or equivalently average over their $m^j$ choices and multiply by $m^j$. For fixed resulting $a$ let $s=s(a)$ count the soft coordinates still remaining. The outside multiplier in the conditional expectation, apart from the $m^j$ choices, is bounded by $C m^{2s}$. Indeed a soft coordinate of $x$ contributes the inverse of a two-miss probability, but when activated also contributes the product of the probabilities of avoiding $a$, of order $m^{-2}$. In the bulk there is just $j=0$ and the same bound applies. All implied constants are uniform. In what follows an activated contribution means its term with this multiplier and the factor $m^j$ **included**, to be averaged over the indicated choices. For $j=0$ use the same convention, whether in $V$ or $U$.

At a position where the input pair $b$ is allowed by the full centre $a$, let $I$ be the hard coordinates on which its letter is a switching singleton, including the possible parent in checking uniqueness. Write $a^I$ for replacing the indicated entries by $*$. After cancelling the reference product law, the position weight is
$$
 \frac{l_{i,a^I}}{l_{i,a}}\, g_{i,a^I}(z)(b).
 \tag{2}
$$
This is because $(l_{i,a^I}/l_{i,a})P^0_{i,a^I}(b)=P^0_{i,a}(b)$ on this support. Expand (2) by Boolean inversion. The unpinned weight is $g_{i,a}(z)$; a nonempty subset $J$ of hard coordinates forced to be switching singletons has additional weight
$$
 z\,D_{i,J}(b),\qquad
 D_{i,J}(b)=\sum_{I\subseteq J}(-1)^{|J|-|I|}
                          (l_{i,a^I}/l_{i,a})v_{i,a^I}(b).
 \tag{3}
$$
For each hard coordinate expand its remaining all-hit condition by inclusion-exclusion; for a soft one use
$\mathbf1_{\{M\ge2\}}=\sum_{\ell\ge2}(-1)^\ell(\ell-1)\binom M\ell$
where $M$ counts the allowed missing colours. Thus in each coordinate an excluded set consists of any specified extra absence, the chosen absences and the chosen singleton colours. A singleton colour has exactly one pin and is forbidden elsewhere. A pin can be shared across coordinates. At an unpinned position put
$$
 U_i(z)=\Pr_{g_{i,a}(z)}(b_1\notin S_1,\ b_2\notin S_2).
$$
For $r=|S_1|+|S_2|$ and $h$ distinct pins, $r\ge2s+j+h$. A term for fixed sets, singleton designations, sharing and placement uses
$$
 z^h\prod_{\rm pins}D_{\rm pin}\ \prod_{i\ {\rm unpinned}} U_i(z)
 \tag{4}
$$
with the above outside multiplier and inclusion coefficients. In $D_{\rm pin}$ take the indicated cell of (3), or sum over the permissible other coordinate. This formula treats a pin in just one selected coordinate by **not** forcing any further singleton restrictions on the other coordinate. The selected letters in each coordinate are distinct.

## 2. Regular rows: estimates with the losses shown

Recall the row sizes $b_a$ of ER V (21); define
$$
 b_{a,1}=\sum_{|I|=1} b_{a^I},\qquad
 b_{a,2}=b_{(*,*)}\mathbf1_{\{a\ {\rm hard}\}},\qquad
 B_a=b_a+b_{a,1}+m^{-1/2}b_{a,2},
$$
with replacements only on hard coordinates. Set $\xi=1/10$. For a regular averaged row as in ER V §7, the absolute error after subtracting the value and first derivative at zero of its contribution, evaluated at one, is at most
$$
 C m^\xi\left[
   (\mathbf1_{\{s>0\}}+m^{-1}) b_a^2+
   m^{-1} b_a B_a +m^{-2}B_a^2
 \right]\quad(j=0),
 \tag{5}
$$
and for each activated contribution at most
$$
 C m^\xi\left[
   m^{1-j}b_a^2 +m^{-j-1/2}b_a B_a+m^{-j-2}B_a^2
 \right]\quad(j\ge1).
 \tag{6}
$$
Its activated first derivative is bounded by
$$
 C m^\xi\left[m^{1/2-j}b_a+m^{-1-j}B_a\right].
 \tag{7}
$$
Only the averaged row for $a$ itself must be regular, not any of the masked rows.

Here are details. We always have, also with up to two more positions differentiated and removed,
$$
 \prod_{i\ {\rm retained}}U_i(z)
    \le e^{h+2}\exp\left[-\sum_i(1-U_i(z))\right].
 \tag{8}
$$
For $1\le r\le128$, the lower bound on hard marginals and upper bound on hard joint cells in ER V give the right side at most
$C m^{-2r+4\varepsilon r}$, $\varepsilon=10^{-6}$. Indeed the average excluded mass is at least
$[(1-\varepsilon)r-\varepsilon |S_1||S_2|/1000]/m$
and $j_v=2mL+O(m)$. The count of letters is at most $C m^{r-j}$ before the $m^j$ factor for activations. Equivalently, average over the freely chosen distinct letters uniformly within each coordinate, independently across coordinates. The $j$ specified absences are fixed, never used as pin letters.

In a bound on the absolute sum over placements we may allow repeated socket choices once (8) has been used; each marked factor then costs $j_v$ times its **average absolute value** over positions. By ER V (24)–(25), the following scaled averages have the indicated root-mean-square bounds over the free letter choices (fixed powers of $L$ suppressed):
$$
 \begin{array}{c|c}
 m\,\overline{|U_i'|}& C b_a\text{ if }j=0,\quad
                         C\sqrt m\, b_a\text{ if }j>0\\
 m\,\overline{|D_{\rm pin}|}\text{ on a single pin}
                         & C(b_a+b_{a,1})\\
 m\,\overline{|D_{\rm pin}|}\text{ on a shared pin}
                         & C m^{-1/2}(b_a+b_{a,1}+b_{a,2}).
 \end{array} \tag{9}
$$
To check this, $U_i'$ is a signed sum of a bounded number of hard marginal entries and hard–hard cells, since the total signed mass vanishes. A fixed index loses at most $\sqrt m$ compared with the marginal RMS scale. A single pin uses a free marginal minus finitely many cells; even a cell with the other index fixed has the required one-free-index bound. At a shared pin both indices are free and the second squared average gains $1/m$. Ratios of the $l$'s are bounded. Any other scaled pin factor is bounded by a fixed power of $L$ using the hard-letter caps of ER V §7. These statements concern separate averages; Cauchy, not independence between pins, bounds the product of two selected factors.

For $h=0$ take two derivatives of the unpinned product. The zero-exclusion term, if present, is constant. For $h=1$, subtract the linear term by differentiating the unpinned product once and retaining the pin. For $h\ge2$, the constant and linear terms are zero, so simply keep two pin factors for (9) and bound the rest by the caps. Every scaled $1/m$ absorbs its placement factor up to $O(L)$. The total remaining multiplier is at most a fixed power of $L$ times $m^{2s-r+4\varepsilon r}$. Taking $r\ge2s+j+h$ proves (5)–(6) in this range; $h=0,1$ with one marked factor gives (7). This treatment avoids any assumption that the socket rows coincide.

For $r>128$ use the Poisson interpretation of (8): its exponential factor is the probability of avoiding both sets in a Poisson number of independent draws of mean $j_v$ from the **averaged** row at $z$. For each choice of sets, summing singleton designations and placement and sharing costs at most $(C(1+L)^{12})^r$, apart from the outside and selected derivative factors. Indeed process the first-coordinate singleton letters in order, either taking a single pin or summing a shared pin over available second letters. Its summed absolute weight including placements is bounded by $C j_v L^{10}/m$ by the averaged hard marginal cap; remaining second letters are handled the same way. Discard the no-repetition restriction for an upper bound. The inclusion coefficients and $e^{h+2}$ fit by increasing $C$. For two marked factors (or one in (7)) use the absolute mass bound after ER V (25) with the $j_v$ placement factor, even when summing over partners. The choices of marked slots in the grouping cost at most $(2m+4)^2$. Including $m^{2s+j}$ this fits an extra factor
$$
 m^{16}(b_a+b_{a,1}+b_{a,2})^\ell
$$
for $\ell=1,2$ marked factors, for large $m$. In each coordinate the probability of at least $u$ missed allowed colours in the Poisson test is at most
$\binom ku(C m^{-2+2\varepsilon})^u\le(C m^{-1+2\varepsilon})^u$.
Thus if $M_1,M_2$ count the misses and $P=C(1+L)^{12}$, the sum of the remaining bounds is at most
$$
 \mathbb E\left[(1+P)^{M_1+M_2}\mathbf1_{\{\max M_i>64\}}\right]
 \le O(m^{-31})
$$
by Cauchy and the one-coordinate tails (the second moments are bounded, and restricted to more than 64 misses are $O(m^{-62})$). This more than covers the allowed powers of $m$ in (5)–(7), proving them in full.

## 3. The unactivated derivative and summation on regular rows

There is a better bound for the first derivative of the $j=0$ contribution, with **no regularity condition**:
$$
 C(1+L)^6\left[
       b_a/\sqrt m+b_{a,1}/m+b_{a,2}/m^3+
       \mathbf1_{\{v\in V,\ s>0\}}
       (e_a^{\rm av}/P_*+\sqrt{e_a^*}/j_v)
                 \right].
 \tag{10}
$$
We include the direct verification to account for a possible parent. Differentiate the original position formula (2) in one socket at zero. If no output there switches, in a hard coordinate the coefficient is independent of the current permitted input: the other internal inputs have to supply all alternatives. The one exception on $U$ is a hard input equal to the parent letter, when the other inputs may also miss just this letter; the extra coefficient is $O(m^{-2})$. In a soft coordinate, the coefficient distinguishes only a wildcard, the possible parent letter, and other hard letters. The normalized difference from a constant is $O(1/m)$: to matter, the other inputs must miss just two allowed letters including the specified one, whose probability in the unnormalized two-miss test is $O(m^{-3})$. All normalized coefficients are bounded. The two factors multiply by independence. Subtract the constant part using $\sum_b v_{i,a}(b)=0$. The remaining terms are signed marginal or cell values at these finitely many exceptions, each bounded in averaged absolute value by (24)–(25) of ER V. Summing $j_v$ positions gives the first and last terms of (10).

On a switched hard coordinate its letter is a colour other than the centre or hard parent letter, and all other internal positions miss just that alternative among the required ones. The normalized coefficient is $O(m^{-2})$, independent of the prescribed letter within this class. A switched derivative therefore sums $v_{i,a^I}$ over rectangles specified by singletons or complements of finitely many symbols. By (24)–(25) and total signed mass zero these averages cost at most $C(1+L)^5 b_{a^I}$ (use $e_a^{\rm av}\le b_a^2$ on $V$ and bounded $b_a$). This gives the two remaining terms. In particular the bound (10) is uniformly $o(1)$, and $O((1+L)^6/m)$ on hard rows of the bulk, since only the switching terms are then present.

For integrating these estimates, the following preimage observation is useful. For either actual or reference centre weights on $V$ the total weight of all labels giving a fixed masked label by one replacement is at most $C/m$ by the single marginals, and by two replacements is at most one. Compare with $\mu^0_a\asymp m^{-2}$ and use ER V (22). Thus
$$
 \int_V\sum_a(\sigma_v+\sigma_v^\circ)(a)B_a^2
     \preceq m^{1.1}\mathcal D .
 \tag{11}
$$
The factor $m^{-1/2}$ for coincident pins in $B_a$ is needed here. In $U$ the same statements apply to the distribution of $x$ in $p=(x,y)$; for each activated contribution they also apply to $a$ after the indicated uniform average over activated letters. For at least one activation the weight on each resulting $a$ is at most $C/m^2$ even before using any regularity: one coordinate is averaged uniformly over $m$ choices, and if the other is not activated its one-letter marginal is $O(1/m)$. Hence, under either set of weights and with or without activations, ER V (23) gives
$$
 \int_U \sum_p \sigma_v(p)\operatorname{avg}_{a|p} b_a^2
      \preceq m^{-.3}\mathcal D,\qquad
 \int_U \sum_p \sigma_v(p)\operatorname{avg}_{a|p} B_a^2
      \preceq m^{.7}\mathcal D ,
 \tag{12}
$$
and likewise for $\sigma_v^\circ$. The notation $\operatorname{avg}_{a|p}$ here stands for any one of the at most four choices of activated subset with its averaging; inadmissible choices contribute zero.

By (10)–(11) and ER V (22),
$$
 \int_V \sum_a(\sigma_v+\sigma_v^\circ)(a)|G_a'(0)|^2=o(\mathcal D).
$$
Indeed the $b_a,B_a$ terms cost $\preceq m^{-.9}\mathcal D$, the $e_a^*$ term $\preceq m^{-1.3}\mathcal D$, and the squared $e_a^{\rm av}/P_*$ term at most $C(1+L)^{12}(A+E/d)/L^{20}$ since the $e$'s are bounded. By (1), subtract the reference weights from the actual weights in the integrated first derivative; Cauchy with the Hellinger bound for $A$ shows it costs $o(\mathcal D)$.

On $U$ use unflagged vertices only (no hard–hard flags); every row there is regular. By (7), (10) and (12),
$$
 \int_{U,\ {\rm unflagged}}\sum_p
     (\sigma_v+\sigma_v^\circ)(p)|G_p'(0)|^2
        \preceq m^{-1.3}\mathcal D .
 \tag{13}
$$
In (7) the indicated $m^\xi$ may here be replaced by a fixed power of $1+L$: the derivative is taken **at zero**, so in (8) the one-step hard marginals are $1/m+O(m^{-2})$ on compatible letters, and joint masses $O(m^{-2})$; the exponent loss $4\varepsilon r$ is not incurred. In fact the bounded-order calculation now has no powers of $m$ beyond those explicitly listed in (9) and the leading exponents in (7). Thus (12) gives $m^{-1}m^{-.3}$ or $m^{-2}m^{.7}$, as stated. Subtract the reference weights at every unflagged vertex using (1). The Hellinger cost of the conditioning is $B\le m^{1.1}\mathcal D$, so (13) gives an integrated $o(\mathcal D)$ again. Flagged boundary vertices will be estimated directly without a derivative subtraction.

For the nonlinear error in (5) on regular bulk rows, the leading term in brackets costs $\preceq(m^{-.3}+m^{-.9})\mathcal D$ by the soft and total estimates of ER V (22). The next term costs $\preceq m^{-1}m^{(.1+1.1)/2}\mathcal D$ by Cauchy, and the last $\preceq m^{-2}m^{1.1}\mathcal D$. Even after multiplication by $m^\xi$ this is $o(\mathcal D)$. For unflagged $U$ apply (12) to (5) and (6); the leading term is at most $\preceq m^{-.3}\mathcal D$ before $m^\xi$, and the other terms smaller by Cauchy. Hence the same conclusion holds. We have used $\log G(1)\le G(1)-1$ on these rows, summing all activated and unactivated contributions before subtracting the constant and first derivative. In particular an activated term is not being logged or normalized in isolation.

## 4. The irregular rows

For these bounds use the actual singleton placements in (2) at $z=1$, all terms nonnegative. After specifying the switching singletons, unpinned positions must still avoid these colours in the corresponding coordinate. Dropping the requirement that other singletons not occur is an upper bound. Thus the same summation over placements and shared pins as in §2 costs at most $P^r$ for $r$ designated letters, with $P=C(1+L)^{12}$ enlarged for (8), now using nonnegative rows in (2). In a soft coordinate we may either drop the additional absence requirement for a crude bound or select a missing pair by a union bound when specified below. Hard all-hit requirements may be dropped. For $U$ the possible multipliers for the four cases cost at most $C m^4$ altogether, and in this crude estimate any additional specified absence can also be dropped.

Call a compatible hard marginal of the averaged $g$ deficient if below $.9/m$, and denote their total number by $b_{\rm def}$. By (8) and the Poisson interpretation, the sum over singleton sets, including the empty one, is bounded by
$$
 \mathbb E(1+P)^{M_1+M_2}
       \le (1+P)^{b_{\rm def}}\big(1+O((1+L)^{24}m^{-.8})\big),
 \tag{14}
$$
where $M_i$ are counts of missing permitted letters in the Poisson experiment. Indeed each nondeficient letter has no occurrence with probability $\le C m^{-1.8}$; inside a coordinate the Poisson counts are independent and between coordinates use Cauchy. In the hard, unactivated bulk case the outside multiplier is $1+O(1/m)$ and the empty-set term in the sum is bounded by one before that multiplier. No absolute constant loss is needed there.

**Flagged $U$.** Use only hard–hard flags on $U$. If $N_v\ge1$, (14) and ER V §7 give, uniformly in the parent,
$$
 \log G_p(1)\le C L+C N_v\log(2+L).
$$
The integral over these vertices is $o(\mathcal D)$ by ER V (27). This completes the boundary estimate.

**Irregular hard rows in the bulk.** Use the flag count of ER V, adding mixed flags only if its (26) holds. Treat all hard rows of a flagged vertex by (14). At unflagged vertices treat only the rows not certified regular by the average error test in ER V §7. When applying that test and (28) there, use
$\tilde e_a=\overline{\mathbf1_{VV}\mathbf1_{\{r_i(a)\ge m^{-40}\}}e_{i,a}}$:
a replaced row has zero perturbation relative to $W$, so this smaller error suffices in their proofs. We use the improvement
$$
 \int_V\sum_{a\ {\rm hard}} r^0_a\tilde e_a
       \lesssim (E+A)/d .
 \tag{15}
$$
For $r^0_a\gtrsim m^{-2}$ the incidence masses are at least half the centre mass for large $m$, since the loss is at most $C/m^3$. For smaller $r^0_a$ where this comparison is not automatic, the individual centre cell costs $\Omega(m^{-2})$ in $D_0$ (use a sufficiently small fixed cutoff). Below $m^{-40}$ every hard source row is replaced. Otherwise, as in ER V §7, only a bounded number of sockets have $r_i(a)<r^0_a/2$ by the conditional singleton tail. On these use the bounded error and charge $C r^0_a/j_v$ to the cell divergence divided by $d$. This proves (15).

By (14) and (28) of ER V, the logarithm on each such hard row is at most
$$
 C(1+L)^{24}m^{-.8}
    + C\log(2+L)\big(m\tilde e_a+N_v(a)\big).
 \tag{16}
$$
Subtracting (10) only adds $O((1+L)^6/m)$. The total weighted mass of these rows is bounded by $\int_V N_v+C m(E+A)/d$, using $\tilde e_a>c_*/m$ at the unflagged exceptions. Also $\sum r^0_a N_v(a)\lesssim N_v/m$. Thus by (15) and ER V (27) the integrated cost of (16) relative to the derivative is $o(\mathcal D)$: the average error term has factor $O(\log(2+L)/L)$ and the flags have at most $m^{.1}$ times a polylogarithm against $\mathcal D$ before the negative powers.

**Soft rows in the bulk.** At flagged vertices of $V$, (14) gives $\log G_a(1)\le C L+C(N_v+1)\log(2+L)$. The total weight on soft rows is $O(1/m)$ at each vertex, and (10) is bounded, so ER V (27) makes the integrated cost $o(\mathcal D)$. At unflagged vertices there is nothing left if ER V (26) holds. Otherwise we have $A\ge c_\theta L/m$ and treat all unflagged soft rows as follows.

Use the sharper (29) of ER V for arbitrarily small fixed $\gamma$. On an unflagged soft row, designate exactly two missing colours in each soft coordinate by a union bound and any switching singletons in a hard coordinate if present. If $r$ letters in all are designated, the two set sizes have product at most $2r$. By (29) the sum of excluded masses over all internal positions is at least
$$
 j_v\left[
 \frac{(1-3\gamma)r}m-
          \sum_{t\in S_1}R_v(t,*)-\sum_{u\in S_2}R_v(*,u)
          \right].
$$
Applying (8), using $j_v=2mL+O(m)$, gives the upper bound
$$
 (C m^{-2+6\gamma})^r
 \prod_{t\in S_1}m^{2mR_v(t,*)}
 \prod_{u\in S_2}m^{2mR_v(*,u)}
 \tag{17}
$$
for avoidance (absorbing fixed factors per designated letter). At every bulk vertex except a fraction $o_m(1)$,
$$
 m\sum_t R_v(t,*)\le\tfrac12+\gamma,\qquad
 m\sum_u R_v(*,u)\le\tfrac12+\gamma .
 \tag{18}
$$
Indeed both sums before multiplication by $m$ are bounded by the average of $u_{w\to v}/q_i$ over all neighbours, regardless of the joining. At the unconditioned Poisson root the incoming fields at fixed degree are independent with mean $(1+O(L/m))/(2m)$ and second moment $O(m^{-2})$ by ER I. Apply Chebyshev in the good degree band before restricting to the bulk. Exceptional vertices cost $o_m(L/m)=o(\mathcal D)$ by the crude soft bound, since in this case the global price has the stated positive lower bound.

By convexity and (18), the sums over letters of the factors $m^{2mR_v(t,*)}$ and their transposes are at most $C m^{1+2\gamma}$ (concentrating the available mass in one entry maximizes the sum). Thus (17) summed over the designated sets, including the polylogarithmic placement cost, has optional ratio $C(1+L)^{12}m^{-1+8\gamma}=o(1)$ for additional singleton letters. The $2s$ mandatory absences give at most $[C(1+L)^{12}m^{-1+8\gamma}]^{2s}$. After the outside $O(m^{2s})$ factor,
$$
 \log G_a(1)\le32\gamma L+O(\log(2+L)).
 \tag{19}
$$
The soft mass is $O(1/m)$; the derivative (10) is uniformly bounded. Choose $\gamma$ sufficiently small relative to the fixed mixed flag threshold $\theta$ so the total cost is at most $A/8+o(\mathcal D)$. This use of a small *additive* error in (18) is confined to the branch with $A\ge c_\theta L/m$.

## 5. Conclusion

Choose the fixed mixed flag threshold small enough for the regularity criterion of ER V, then $\gamma$ for (19), then $\kappa$ and the hard–hard flag threshold small enough for (29) of ER V and regularity. Finally take the fixed cutoff $\eta$ sufficiently small, also making the $C\eta$ of (19) in ER V less than $1/8$, and choose $c_*$ for the hard rows. All choices are fixed before letting $m$ be sufficiently large. Combining §§2–4 gives
$$
 \int_{V\cup U}\sum_p\sigma_v(p)\log G_{v,p}
       \le A/8+o(\mathcal D).
$$
Therefore (19) in ER V implies
$$
 0\le -\tfrac34 A-\tau B-c_\kappa E-c\lambda F+o(\mathcal D).
$$
This forces $\mathcal D=0$. By (5) of ER V also $K=0$; equivalently one may return to the upper bound on the full $\mathcal F$ before replacing its left side by zero in (19). We conclude $\mathcal F\le0$, proving **ER II (8)**. No strictness is required. $\square$

For each sufficiently large **fixed** $k$, [ER I](ER-OPTIMIZER.md) gives a unique crossing $d_k^*$ of the small-mean fixed-point rate in the interval $d=(2k-1)\log k-c$, $0\le c\le2$, and identifies this with the published ACG upper criterion. In the positive part of this interval [ER II](ER-LOCAL.md), [ER III](ER-PRUNING.md) and the estimate just proved yield colourability whp at every strictly smaller density. Take a density strictly between a desired $d<d_k^*$ and the crossing, still in the positive interval. For $d>d_k^*$ use [ACG Theorem 1.3](https://arxiv.org/pdf/1812.09691). Thus the proposed matching theorem is
$$
 \boxed{\displaystyle
 \lim_{n\to\infty}\Pr\big(G(n,d/n)\text{ has a proper }k\text{-colouring}\big)
   =\begin{cases}1&d<d_k^*,\\0&d>d_k^*.\end{cases}}
$$
This does not assert the value at equality, any explicit lower cutoff on $k$, or simultaneous growth of $k$ with $n$. The proof is a research draft for independent review.

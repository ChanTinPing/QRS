# A common projection proof for the two Gram comparisons

**Verification scope.** The raw chart comparison in §2 is checked in
[Projection.lean](../../../../lean/lean-4.34.1/Response/QRS/Gram/Projection.lean), with §4's
direct SAT call in [Gram.lean](../../../../lean/lean-4.34.1/Response/SATModel/Gram.lean).
The [finite selected comparison](../../../../lean/lean-4.34.1/Response/QRS/Gram/Selected.lean)
of §3 and the [response itself](../../../../lean/lean-4.34.1/Response/QRS/Gram/Insertion.lean)
are checked from the two matrix tests below. In §5 the route from
[explicit coefficient bounds](../../../../lean/lean-4.34.1/Response/QRS/Gram/Probe.lean)
to [matrix order](../../../../lean/lean-4.34.1/Response/QRS/Gram/Scale.lean) and back is
checked in Lean. The [actual record converse](../../../../lean/lean-4.34.1/Response/QRS/Gram/RawConverse.lean)
uses finite positive oriented columns, an output guard and a negative
direction of the pullback; see `Probe.raw_iff_step`. The [calibrated converse](../../../../lean/lean-4.34.1/Response/QRS/Gram/CalibratedConverse.lean)
uses the same geometry on one strictly interior prior and two finite
experiments, including actual selection and renormalization. See
`Probe.trials_iff_step` and `Probe.raw_iff_trials` for the precise
hypotheses. The spectral wording, general probability laws and rank-one
exception are mathematical proofs, not Lean claims.

Sections 1–4 give a sufficient test for
finite interfaces, including singular tables and different input and
output alphabets. Section 5 proves a converse by finite differences. It shortens the argument for nonexpansion; the sharp
operator norms in [WT-INSERTION §2](WT-INSERTION.md) are a different question.

## 1. Which matrix to check

Write $b_A(x,y)=x^\top A y$. The input compatibility table $A$ and output
table $C$ are nonzero symmetric entrywise nonnegative matrices. A common
insertion is a nonnegative matrix $M$ on **raw** answer masses. Pull back
the output comparison to the input alphabet, allowing one change of units:

$$
        B=c^{-1}M^\top C M,\qquad D=B-A,\qquad c>0.                \tag{1}
$$

Check that **$B$ has just one positive eigenvalue and $D$ is positive
semidefinite**. It suffices for $C$ to have one positive eigenvalue,
since $B$ then has at most one and $B\ge A$ in quadratic-form order
supplies a positive direction. The same order implies that $A$ also has
just one. Zero eigenvalues are allowed. The sign of the difference in
(1) is a matrix condition on signed vectors, not an entrywise comparison.

Why this order? At a common scale the old comparison has all of the
new coordinates plus some extra ones. For an entrywise positive $e$
normalize $b_B(e,e)=1$, and let $s(x)=b_B(e,x)$. The orthogonal
complement of $e$ in the $B$ form is nonpositive, so $ss^\top-B=U^\top U$
where $s$ is viewed as a column of coefficients. Write $D=V^\top V$.
Set $u(x)=Ux/s(x)$, $v(x)=Vx/s(x)$ and $w(x)=(u(x),v(x))$.
For nonnegative $x$ with $s(x)=0$, both $Ux$ and $Vx$ vanish, by
$0\le b_A(x,x)=s(x)^2-\|Ux\|^2-\|Vx\|^2$. Set both charts to zero there.
For all nonnegative records we have

$$
 \begin{split}
 b_A(x,y)&=s(x)s(y)(1-w(x)\cdot w(y)),\\
 b_B(x,y)&=s(x)s(y)(1-u(x)\cdot u(y)).
 \end{split}                                                       \tag{2}
$$

Both charts lie in the closed unit ball. Positive input diagonal puts
both in the open ball and implies positive output diagonal. Thus
checking positive diagonals suffices for all cross-pairs on that list.

### Two tests on the input alphabet

The caller need not supply coordinates. Normalize an anchor $e$ by
$e^\top B e=1$ and put $s=Be$. Use the following two tests:

$$
                   ss^\top-B\succeq0,\qquad B-A\succeq0.
$$

The first is a property of the output comparison restricted to reachable
directions; the second compares the response with the input. Indeed
$z^\top(ss^\top-B)z=-b_B(z-b_B(z,e)e,z-b_B(z,e)e)$. So the first test
asks for nonpositivity on the hyperplane $b_B(z,e)=0$. In particular
the anchor can be any unit positive direction for that form. Use
a strictly positive anchor for nonnegative records so the chart scales
are positive wherever required.

[Anchor.lean](../../../../lean/lean-4.34.1/Response/QRS/Gram/Anchor.lean) proves the
hyperplane equivalence and constructs both charts from the two tests
using finite positive-semidefinite factorizations. It proves both
comparisons for $A,B$. [Insertion.lean](../../../../lean/lean-4.34.1/Response/QRS/Gram/Insertion.lean)
then takes $M^\top CM=cB$ and returns the raw and selected comparisons
on the actual output alphabet.

## 2. Fixed coefficients on raw records

For $\sum_i a_i=0$ and nonnegative records with positive input diagonal,
let $E_A=-\sum_{i,j} a_i a_j\log b_A(x_i,x_j)$. Terms depending on only
one endpoint drop out. The log series gives

$$
         E_A=\sum_{j\ge1}\frac1j
         \left\|\sum_i a_i w(x_i)^{\otimes j}\right\|^2.           \tag{3}
$$

The energy $E_C$ after $M$ is (3) with $u$ instead of $w$, since $\log c$
also cancels. This projects away every term involving $v$; hence
$0\le E_C\le E_A$. No adjoint, growth estimate, or iteration is needed.

## 3. Calibrated experiments with selection, including random priors

Draw a prior $x$ from a prescribed law. Given $x$, two experiments draw
posteriors $p$ in the simplex, both of mean $x$. Let $H(dx,dp)$ be the
difference of the joint laws. Write $\ell(z)=z\log z$ with $\ell(0)=0$.
Take independent copies in the signed quadratic form

$$
 G_A(H)=\iint\ell\left(\frac{b_A(p,q)}{b_A(x,y)}\right)
                     dH(x,p)\,dH(y,q).                            \tag{4}
$$

Assume $b_A(x,x)>0$ almost surely and $E|\log b_A(x,y)|<\infty$ for
independent priors. Zero posterior compatibilities are allowed.

**Update each channel separately.** Write $m(z)=\mathbf1^\top Mz$.
The prior is sent to $Mx/m(x)$ under the original prior law; there is
**no selection of the external prior**. At fixed $x$ multiply the
conditional report law by $m(p)/m(x)$ and send $p$ to $Mp/m(p)$,
discarding zero-weight branches. The weights integrate to one by
calibration, and the conditional mean of the new report is the new
prior, also when distinct priors merge. The positivity assumption
implies $m(x)>0$. Denote the resulting difference by $H'$.

**Identity.** With $w^{\otimes 0}=1$,
$$
 \begin{split}
 G_A(H)&=\sum_{j\ge2,\ t\ge0}\frac{\|F_{j,t}(w)\|^2}{j(j-1)},\\
 F_{j,t}(w)&=\int \frac{s(p)}{s(x)}\,
           w(p)^{\otimes j}\otimes w(x)^{\otimes t}\,dH(x,p).
 \end{split}                                                       \tag{5}
$$
The output $G_C(H')$ has **exactly the same formula with $u$ in both
tensor factors**. In particular $0\le G_C(H')\le G_A(H)$. The difference
is the sum of squared discarded coordinates with their displayed weights.
This is not a claim of a strict gap.

**Proof.** First restrict the external law on both sides to
$b_A(x,x)\ge\delta>0$, without changing the conditional channels.
The input chart (2) gives the likelihood as
$$
 \frac{s(p)s(q)}{s(x)s(y)}
 \frac{1-w(p)\cdot w(q)}{1-w(x)\cdot w(y)}.
$$
In the signed integral the log denominator and the two single-end
log scales disappear: holding one end fixed, the integral of the other
posterior vector against its conditional signed difference is zero.
Factors $s(p)\log s(p)$ at zero are interpreted by continuity. Now use
$(1-z)\log(1-z)=-z+\sum_{j\ge2}z^j/[j(j-1)]$; the linear term vanishes
since $s(p)w(p)$ is linear in $p$. The reciprocal prior factor expands
geometrically. Its convergence is uniform at the cutoff, and the
posterior series is absolutely uniform even at the boundary. This proves (5).

On output use the chart of the *pulled-back* table. The scale of a
normalized image is proportional to $s(p)/m(p)$ and its coordinates
are $u(p)$. Equivalently, the output likelihood is
$$
 \frac{m(x)m(y)}{m(p)m(q)}\,\frac{b_B(p,q)}{b_B(x,y)} .
$$
The two conditional report weights cancel the outside mass ratios
exactly. Inside the logarithm the mass ratios contribute only
single-end terms, which vanish by the same calibration. A killed report
has $Mp=0$, hence $s(p)=0$, and contributes zero. Thus the same expansion
uses $s(p)/s(x)$ and $u$, proving the output identity.

To remove the cutoff, note that
$$
 |v(x)\cdot v(y)|\le
 \sqrt{(1-\|u(x)\|^2)(1-\|u(y)\|^2)}\le 1-u(x)\cdot u(y).
$$
Therefore $b_A(x,y)\le 2b_B(x,y)$ even though $D$ may have negative
entries. Both the old and the new normalized
likelihoods have conditional mean one, are bounded above respectively by
$\max A_{ij}/b_A(x,y)$ and
$\max C_{ij}\,m(x)m(y)/(c\,b_B(x,y))$, and satisfy
$\ell(z)\ge-1/e$. These bounds justify convergence in (4). In (5),
$E[s(p)/s(x)\mid x]=1$ makes the features bounded after averaging.
The squared norms converge in the Hilbert sum because the same integral
bound applied to the difference of any two cutoffs gives a vanishing
squared norm on the omitted priors. Thus no moment or integrability
condition on *posterior* inverse masses is needed.

### Finite-table interface

[Selected.lean](../../../../lean/lean-4.34.1/Response/QRS/Gram/Selected.lean) checks this
comparison directly on finite signed lists. An index $i$ identifies a
report and its prior label $g_i$. Write $c_i$ for its signed probability,
$t_i=s(p_i)/s(x_i)$ for its scale and $m_i=m(p_i)/m(x_i)$ for its
relative selection rate. Put $P_i=w(p_i)$, $A_{g_i}=w(x_i)$. The
actual likelihood, **before** removing any log terms, is

$$
              t_i t_j\frac{1-P_i\cdot P_j}{1-A_{g_i}\cdot A_{g_j}} .
$$

1. **balance_chart.** Calibration gives $\sum_i c_i p_i F(g_i)=0$
   for every scalar test $F$. At fixed prior, $t_i$ and $t_iP_i$ are
   linear in $p_i$. Hence $c_i t_i$ annihilates the constant and
   all first moments of $P_i$ separately on each prior fibre.
2. **center_channel.** This balance removes the two log scales, the
   log denominator and the linear term. The remaining kernel under
   weights $c_i t_i$ is
   $[(1-z)\log(1-z)+z]/(1-a)$ where $z=P_i\cdot P_j$ and
   $a=A_{g_i}\cdot A_{g_j}$.
3. **centered_project.** Projecting either bank of coordinates removes
   squares in (5). The posterior expansion is checked on the full
   interval $[-1,1]$, including opposite and coincident unit vectors;
   the prior chart stays in the open ball.
4. **selected_project.** On the output, use coefficients $c_i m_i$
   and scales $t_i/m_i$. Their product is still $c_i t_i$, including
   zero selection because $m_i=0$ implies $t_i=0$. Projected balance
   follows from input balance. No second calibration assumption or
   extra change of the prior law enters the comparison.

The finite theorem permits separate projections of the posterior and
prior coordinates. For (1) both projections simply discard the $v$
coordinates of (2). In the matrix interface, **response_balance**
checks separately for each experiment at a fixed prior that the new
record weights sum to one and have posterior mean $Mx/m(x)$.
**response_energy** compares actual normalized likelihoods, with
$m_i=0\Rightarrow t_i=0$ now automatic: a nonnegative vector of
mass zero satisfies $Mp_i=0$, so $p_i^\top Be=0$ by (1). The limit
over general prior laws is not part of this finite statement.

## 4. What actually shortens in 3-SAT

Use the opposite-sign comparison and survival update in
[WT-INSERTION (8)](WT-INSERTION.md#3-sat-strict-in-every-direction-but-no-uniform-gap).
Here $C=A$, $c=uv$ for the two positive survival factors, and direct
multiplication gives
$$
   (uv)^{-1}M_{u,v}^{\top} A M_{u,v} - A
                =(1-uv)e_{\rm free}e_{\rm free}^{\top}.          \tag{6}
$$
The output form has one positive direction, so (3) is the physical
nonexpansion directly. Even the matrix calculation can be avoided.
The existing [Lean file](../../../../lean/lean-4.34.1/Response/SATModel/Gram.lean) has
**cost_step**, **energy_sum** and **powers_eq**. For the series term of
order $j$ the latter expands the energy numerator as
$$
 \sum_{k=0}^j {j\choose k}(2r)^k
       \left(\sum_i a_i\,\mathrm{size}_i^k\,
                      \mathrm{contrast}_i^{j-k}\right)^2 ,
$$
where $r=1$ before insertion and $r=uv$ afterwards. Every summand
decreases. In Lean, **energy_project** supplies the single lost
coordinate $\sqrt{2(1-r)}\,\mathrm{size}$ to **QRS.Gram.log_project**;
**contraction** then applies **cost_step** and cancels the constant.
The proof no longer uses the swapped insertion, an orbit growth bound
or an iteration. **powers_eq** remains useful in the sharper
[two-probe estimate](../../../../lean/lean-4.34.1/Response/SATModel/Taps.lean).

The selected comparison above applies to the same fixed common insertion
on the three-state record experiment. It is not a replacement for the
SAT clause comparison with a fresh random third input, for the marked
Poisson identity, or for the lower-side sign check. The corresponding
colouring example also distinguishes two objects: a hard-colour **edge**
has a one-positive-direction compatibility, while the **whole star** on
single-missing-colour states already has two positive directions at
three colours. See [the finite tests](ONE-MORE-GROUP.md#4-two-checks-on-the-interface).

## 5. Is this just a sufficient test? A one-line-of-records converse

Here is an elementary converse for finite nonzero symmetric entrywise
nonnegative tables $A$ and $P=M^\top C M$ on the same input alphabet.
$P$ denotes the **unscaled** pullback. All occurrences of rank refer to
the pulled-back table, not to $M$. No invertibility assumption is made.
Fix any one strictly positive prior $x$. The following are equivalent:

1. The raw input and output energies are nonnegative on positive records
   and $E_P\le K E_A$ for some finite $K$ on all finite centered lists.
2. At $x$, the input and output likelihood energies are nonnegative
   and the output is bounded by $K$ times the input for some finite $K$
   on all pairs of finite calibrated experiments.
3. $A,P$ each have exactly one positive eigenvalue, and either $P$ has
   rank one or there exists $c>0$ with $P-cA\succeq0$.

In both comparisons the bound may then be taken to be **one**, even
for the random prior laws of §3 (in the rank-one exception also require
that the output comparison is defined and integrable). Thus failure of the order test for
two one-positive-direction tables of output rank at least two means
**unbounded amplification**, not just a loss of the constant one.
Testing arbitrary finite differences on lines through $x$ suffices.
Rank one is exceptional because the output pair kernel factors into
two one-end scales, so both output energies vanish. For (2) the output
is the selected channel of §3: the common prior is transformed, not
held numerically equal to its input value.

**How to test a line.** For a nonzero table $F$ set $f_F=b_F(x,x)>0$.
Take $y_t=x+tv$ for small $t$, so $y_t$ is strictly positive. Write
$$
 \frac{b_F(y_t,y_s)}{f_F}
  =(1+\alpha_F t)(1+\alpha_F s)-\beta_F ts,\qquad
 \alpha_F=\frac{b_F(x,v)}{f_F},\qquad
 \beta_F=\alpha_F^2-\frac{b_F(v,v)}{f_F}.                        \tag{7}
$$
The $n$th forward difference at zero with increment $h$ has weights
$a_i=(-1)^{n-i}{n\choose i}$ and nodes $t_i=ih$, $0\le i\le n$. For
$n\ge1$ the weights sum to zero. For $n\ge2$ even
$\sum_i a_i y_{t_i}=0$. This latter relation gives a legitimate
experiment test: put mass difference $\epsilon a_i |y_{t_i}|_1$
at the normalized point $y_{t_i}/|y_{t_i}|_1$. Its positive and
negative parts have the same vector mean before normalization. Complete
both by the same residual atom to reach $x$, possible for sufficiently
small $\epsilon>0$ because $x$ is interior. Equivalently carry out the
completion on the two sides before merging coincident atoms.

For a direct [finite implementation](../../../../lean/lean-4.34.1/Response/QRS/Gram/Experiments.lean),
let $p_i$ be normalized reports and $c_i=a_i |y_{t_i}|_1$. Then
$\sum c_i p_i=0$ and $\sum c_i=0$. Take weights $\epsilon |c_i|$
and $\epsilon(|c_i|+c_i)$. At small positive $\epsilon$ both lists
leave exactly the same strictly positive residual mass and the same
strictly positive residual vector to reach $x$. Divide that vector by
that mass to get one shared additional report. The signed weight
difference at that report is zero, even after conditional selection.

The raw kernel on this relation is $-\log(b_F/f_F)$. For the
experiment test the effective kernel, after removal of the common
$\epsilon^2$, is $\ell(b_F/f_F)$ on the unnormalized points. Indeed,
normalization and conditional selection cancel outside the logarithm,
and the resulting single-end log terms vanish by the vector relation.
This applies equally to the input $A$ and the pulled-back output $P$.

The quadratic form of the $n$th difference, divided by
$(n!h^n)^2$, tends to the coefficient of $t^n s^n$ in the respective
kernel. This follows by Taylor expansion at zero, since lower powers in
either variable are annihilated. Call the comparison order $d=1$ for
raw and $d=2$ for experiments. For $n\ge d$, the coefficient is
$$
 Q_{F,d,n}=\sum_{j=d}^n
  \frac{\beta_F^j}{(j)_d}
  {n-d\choose j-d}^{\!2}\alpha_F^{2(n-j)},\qquad
 (j)_1=j,\quad (j)_2=j(j-1).                                    \tag{8}
$$
To see this, put $L(t)=1+\alpha_F t$. After dropping terms of
degree less than $d$ in at least one variable, the two series are
$$
 \sum_{j\ge d} \frac{\beta_F^j}{(j)_d}
 \frac{t^j}{L(t)^{j+1-d}}\,\frac{s^j}{L(s)^{j+1-d}}.
$$
The binomial expansion gives (8), also for negative $\beta_F$.

**A shorter verification of the needed inequality.** There is no
need to interchange two differentiations and an infinite sum. Take
$v$ orthogonal to $x$ for $A$. The input kernel is a scalar series in
$ts$, so the [normalized product stencil](../../../../lean/lean-4.34.1/Response/QRS/Gram/Stencil.lean)
extracts its exact coefficient. For the output, when $\beta_P\ge 0$,
the signed quadratic form is a sum of nonnegative squares. Keep only
$j=d,\ldots,n$ and drop the rest **before** taking the limit. The
stencil applied to $t^j/(1+\alpha_P t)^{j+1-d}$ tends, after dividing
by $h^n$, to $\binom{n-d}{j-d}(-\alpha_P)^{n-j}$. This follows
from the negative binomial series after removing the lower moments.
These finitely many squares give exactly (8) as a lower bound on
the output limit inferior. That is enough to transfer each comparison
to the coefficients. [Lean verification](../../../../lean/lean-4.34.1/Response/QRS/Gram/Limits.lean).

**Nonnegativity detects the inertia.** For either table, if there is
a second positive direction, choose $v$ with $b_F(x,v)=0$ and
$b_F(v,v)>0$. Then $\alpha_F=0$, $\beta_F<0$. Take $n=1$ in the
raw comparison or $n=3$ in the experiment comparison: (8) is strictly
negative. The sufficiency of one positive direction follows from
(3) and (5) with zero increment. This also explains why testing
only the second derivative of a calibrated experiment can miss the
sign obstruction.

**A finite bound on each line forces cone inclusion.** It is enough to
test $v$ with $b_A(x,v)=0$. The bound $K(v)$ may depend on the direction;
it must work for all $n\ge d$ on that one line. Put
$\delta=-b_A(v,v)/f_A$, $\alpha=\alpha_P$, $\beta=\beta_P$.
On this line the input (8) is $\delta^n/(n)_d$. When $\beta>0$ the
output is at least
$$
 \frac{\beta^d}{(n)_d(n-d+1)}
            \big(|\alpha|+\sqrt\beta\big)^{2(n-d)}.               \tag{9}
$$
Indeed replace each denominator by $(n)_d$ and apply Cauchy to the
$n-d+1$ binomial terms. The finite bound forces
$$
                   |\alpha|+\sqrt\beta\ \le\sqrt\delta,           \tag{10}
$$
since at $n=d,d+1$ it forces $\delta>0$ and an exponential beats
a linear factor.

To check the cone, write $z=t x+v$ with $b_A(x,v)=0$. Suppose
$b_A(z,z)\ge0>b_P(z,z)$. Then $t^2\ge\delta$ and
$(t+\alpha)^2<\beta$. In particular $\beta>0$ *automatically*, and
(10) gives $|t|\le |t+\alpha|+|\alpha|<\sqrt\delta$, a contradiction.
There is no limiting argument at $\beta=0$.

**A matching converse for the coefficient tests.** In fact these
particular tests work at every integer order $d\ge1$, using
$(j)_d=j!/(j-d)!$. Write $A[z]=b_A(z,z)$ and similarly for $P$.
Assume $A[z]\ge0\Rightarrow P[z]\ge0$ and both normalized forms have
one positive direction, so $\delta,\beta\ge0$. If $\beta=0$ the output
vanishes. Otherwise $t=-\alpha$ gives $\alpha^2<\delta$; taking
$t=\pm\sqrt\delta$ opposite to the sign of $\alpha$ gives (10).
Put $m=n-d$, $j=d+i$ and $S=\sqrt\beta+|\alpha|$. The identity
$$
 \binom mi\,\frac{(n)_d}{(j)_d}=\binom nj
$$
splits the scaled summand of $(n)_d Q_{P,d,n}$ into the product
$$
 (\sqrt\beta)^d
 \left[\binom mi(\sqrt\beta)^i|\alpha|^{m-i}\right]
 \left[\binom nj(\sqrt\beta)^j|\alpha|^{n-j}\right].
$$
Bound the last bracket by $S^n$, sum the first bracket to $S^m$ and
use $(\sqrt\beta)^d\le S^d$. The result is at most
$S^{2n}\le\delta^n$. Thus line-dependent finite bounds already imply
the common bound **one**. Orders $d>2$ here concern the explicit
coefficient tests only; no new probabilistic interpretation is needed.

**One scalar suffices.** For $A[y]=1$ and $A[z]=-1$ the roots of $A[y+tz]=0$ have opposite
signs and product $-1$. Mix them to make $Et=0$; then $Et^2=1$.
Cone inclusion yields $0\le E P[y+tz]=P[y]+P[z]$. By rescaling, this
says
$$
 \sup_{A[z]<0}\frac{P[z]}{A[z]}
 \ \le\ \inf_{A[y]>0}\frac{P[y]}{A[y]}.
$$
The left side is strictly positive: because $P$ has rank at least
two and just one positive direction it admits a negative vector, and
cone inclusion makes that vector $A$-negative. The right side is
finite by evaluating at $x$. Any intervening $c$ gives $P-cA\succeq0$,
using cone inclusion also at $A[z]=0$. This proves necessity. Sufficiency
follows from §§1–3. This last step is the homogeneous quadratic
alternative, proved here directly to include singular forms.

**Operational reading.** In a nondegenerate comparison it is enough
to ask if the pulled-back table dominates a positive multiple of the
old one in quadratic-form order. There is no intermediate regime
requiring some large finite amplification constant. To refute a proposed
universal comparison, a direction violating (10) yields arbitrarily
bad finite differences near a single prior by (8)–(9). The allowed
number of records grows with the desired amplification; this is not
a two-record test for arbitrary tables.

### Test only reachable outputs: two records or four columns

One does not have to certify the geometry of $C$ away from the range
of $M$. Put $P=M^\top C M$, let $x$ be a strictly positive probability
column, and suppose $P[x]>0$. Assume $M\ge0$ entrywise, $C$ symmetric,
and $P[y]\ge0$ for all strictly positive probability columns. All
such columns survive: otherwise nonnegativity would imply $M=0$.

The following tests are equivalent.

* **Two records.** For every positive column $y$ with $P[y]$ and
  $b_P(y,x)$ positive, require
  $2\log b_P(y,x)-\log P[y]-\log P[x]\ge0$.
  These are the two output records $Mx,My$ with opposite coefficients.
* **Four columns.** For every common list of four strictly positive
  probability columns, take any two probability vectors on that list
  with the same barycentre $x$. Require nonnegative output likelihood
  energy of their signed difference after conditional selection.
  Zero weights are allowed. The transformed prior is $Mx/|Mx|_1$,
  and the multiplier on report $y$ is $|My|_1/|Mx|_1$.
* **One matrix.** For $s=Px/\sqrt{P[x]}$ require $ss^\top-P\succeq0$.

For the raw test exponentiate the inequality. The converse follows by
perturbing $x$ a small distance along each $P$-orthogonal direction.
For the calibrated test use that same line with unnormalized columns
$x+thv$ at $t=-3,-1,1,3$. On the first and third take weights
$1/4,3/4$; on the second and fourth take weights $3/4,1/4$.
Divide each column by its mass and multiply its weight by that mass.
Both means remain $x$, so both weight sums are one. The difference
up to sign, divided by 12 before normalization, is precisely the
stencil that kills degrees $0,1,2$ and has cubic moment one.
After canceling the two normalizations, the limit divided by $h^6$
for this scaled difference is $\beta_P^3/6$. Nonnegativity implies
$P[v]\le0$ for every $v$ orthogonal to $x$. This is exactly the
matrix test by the anchor criterion. Conversely, the matrix test
implies nonnegative energy by the chart expansion.
See [Reachable](../../../../lean/lean-4.34.1/Response/QRS/Gram/Reachable.lean) and
[Observable](../../../../lean/lean-4.34.1/Response/QRS/Gram/Observable.lean).

**Why four, rather than three?** (Mathematical note, not a Lean claim.)
Assume all mutual pairings on positive columns are strictly positive.
Merge coincident reports. Two distinct laws on at most three columns
with a common mean can differ only on a line: their signed difference
annihilates both the constant and the column vector. With three distinct
locations its coefficients are therefore a scalar multiple of the
second divided-difference weights. Parametrize the line by $u$ and write
$B(u,v)=a+b(u+v)+cuv$ for its pairing. Throughout the rectangle spanned
by the reports the pairing stays positive. For $F=\ell(B/P[x])$,
$
 \partial_u^2\partial_v^2 F(u,v)
    =\frac{2(ac-b^2)^2}{P[x]\, B(u,v)^3}\ge0 .
$
Applying the second divided difference in both variables now gives
nonnegative energy (the scalar multiplier is squared). Thus three
columns always pass. For example let $M=I$ and $P=C$ fix the first
coordinate and swap the last two. At the uniform prior, $(2,-1,-1)$
is an orthogonal positive direction, so four columns detect failure.
The claim concerns the size of the **union** of both supports.

This count is for the **sign** only. For bounded amplification the
comparison still ranges over all finite sizes. With an input table $A$
symmetric and nonnegative on positive probability columns, $A[x]>0$,
and a negative direction of $P$, the four-column sign test lets one
use the exact order criterion above. A finite bound at $x$ then gives
bound one at every strictly positive probability prior $y$ with
$A[y]>0$. This implication itself does not require the separate
assumption $P[y]\ge0$ on all such columns.

### A genuine separating example

With two states (hard, free), reject only a pair of hard answers. Use
the same compatibility on both sides and a valid substochastic update:
$$
 A=C=\begin{pmatrix}0&1\\1&1\end{pmatrix},\qquad
 M=\frac14\begin{pmatrix}4&2\\0&1\end{pmatrix}.
$$
A hard answer remains hard; a free answer becomes hard with probability
$1/2$, stays free with probability $1/4$, and is discarded otherwise.
One has
$$
       M^\top A M=\tfrac14 A+\tfrac1{16}e_2 e_2^\top.
$$
Both comparisons therefore pass. Yet the only possible reverse matrix is
$A^{-1}M^\top A=\frac14\left(\begin{smallmatrix}1&-1\\0&4\end{smallmatrix}\right)$,
which has a negative entry. This example separates the order test from
the existence of a nonnegative reverse even for a deterministic choice
of a two-state substochastic response table.

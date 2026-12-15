# Which insertions are stable? Two different Gram tests for a Query–Response System

**Research / proof-planning note, not a list of release theorems.** The
abstract reverse-with-growth lemma is [formalized](../../../../lean/lean-4.34.1/Response/QRS/Gram/Growth.lean).
SAT now uses a shorter [direct projection](GRAM-PROJECTION.md#4-what-actually-shortens-in-3-sat)
on the same coordinates needed for quantitative bounds. The sharper
spectral and necessity statements below are separated for review and
formalization; they are not inputs to the existing SAT threshold proof.

A query reports a nonnegative vector of answer masses. Its sum is the
frequency of the record, not a dispensable scale. In the finite setting the
[local merge rule](../../../qrs/README.md)
makes a one-slot insertion with the background fixed a nonnegative
matrix $M$. It does **not** impose either test below. The distinction is
already visible on two letters.

* **Record test.** With signed coefficients of total mass zero, compare
  record directions, keeping the coefficients fixed when a record is
  rescaled. For any continuous scalar compatibility cost φ, comparing two
  multiples of the same record then requires
  φ(s²) + φ(t²) = 2φ(st) for all positive s and t (normalize the
  common record's self-compatibility to 1). This is midpoint affinity in
  log coordinates. With lower compatibility costing more, the resulting
  cost is `-log` up to an additive constant and a positive change of units.
  Rescaling either record adds only a one-argument term, which cancels under
  centering. This does not discard the record's mass when updating it.
* **Experiment test.** Compare two channels with the *same prior*, so the
  difference has zero first vector moment. Here the actual probability
  weight travels with the report. For two successive likelihood factors
  `L` and `B`, the pointwise accounting is
  `ell(L B) = B ell(L) + L ell(B)`: the old cost is carried at the new
  weight, and the fresh cost is paid at the old weight. Dividing by
  `L B` makes the cost per unit mass additive on products, so a continuous
  cost of this form is proportional to `t log t`. The prior itself can
  be random.

These requirements explain the choice of costs. They are not further
merge axioms and do not establish Gram positivity or contraction.

The extra vanishing moment squares the sharp uniform contraction factor.
The existence of the factor is a condition on the **whole** Lorentz cone,
not just the positive orthant where records are queried.

## 1. A formalization-sized sufficient criterion

Let $X$ be the allowed records, and $b(x,y)>0$ a symmetric compatibility
on $X\times X$. For a finite list $h=\sum c_i[x_i]$, $\sum c_i=0$, put
$$
 E(h)=\sum_{i,j}c_i c_j\,[-\log b(x_i,x_j)].
$$
Assume $E\ge0$ on every such list. Write $M h$ for the same list after
applying $M$ to each point, **without** reweighting the coefficients.

**Proposition (reverse insertion).** Suppose $M,N:X\to X$,
$b(Mx,y)=b(x,Ny)$, and for each fixed finite list the absolute log
compatibilities along alternating forward and reverse insertion grow at
most linearly in the number of insertions. Then $E(Mh)\le E(h)$.
It suffices that $|\log b(x,y)|\le L(x)+L(y)$ and each application of
$M$ or $N$ increases $L$ by at most a fixed constant. Neither
commutation nor a stationary law is required.

Indeed let $h_0=h,h_1=Mh_0,h_2=Nh_1,h_3=Mh_2,\ldots$. By symmetry
$E(h_{j+1})=\langle h_j,h_{j+2}\rangle$. Positivity gives the
Cauchy inequality, so
$$
  2\sqrt{E(h_{j+1})}\le \sqrt{E(h_j)}+\sqrt{E(h_{j+2})}.
$$
A positive first increment would force quadratic growth of $E$.
The proof in fact only needs $E(h_j)=o(j^2)$ along a subsequence.

For a finite alphabet take $b(x,y)=x^\top A y$ with nonzero symmetric
entrywise nonnegative $A$, and let $X$ consist of strictly positive
records. Nonnegative $M,N$ with no zero rows preserve $X$.
The reverse condition is $M^\top A=AN$. Every coordinate of a
transformed positive record lies between its previous minimum times the
smallest row sum and its previous maximum times the largest row sum,
so the log bound is automatic. Zeros in $A$ do no harm. On a smaller
invariant support one must check positive compatibility for **all**
cross-pairs used; the same linear bound follows by keeping one
positive path in the finite tables and bounding the total from above.
Changing the support during the recursion without checking cross-pairs
would not suffice.

**Where positivity enters.** $E\ge0$ on all positive records is
equivalent to $A$ having only one positive eigenvalue (multiplicities
counted). Choose a positive $e$ with $b(e,e)=1$. By inertia,
$b(x,y)=s(x)s(y)(1-u(x)\cdot u(y))$, where $s(x)=b(e,x)$ and
$s(x)u(x)$ is linear. For strictly positive records $s>0$ and $\|u\|<1$.
One-argument terms disappear and
$$
 E(h)=\sum_{j\ge1}j^{-1}\Big\|\sum_i c_i u(x_i)^{\otimes j}\Big\|^2. \tag{1}
$$
Conversely if $v\perp_b e$ with $b(v,v)>0$, then $[e+tv]-[e]$
has energy $-\log(1+t^2 b(v,v))<0$ for small nonzero $t$. The
criterion applies also to singular $A$ by dropping the zero directions.
The [posterior entropy calculation](../../../shared/posterior-gram.md)
uses a different pairing. Its power series after cancellation starts at
$j=2$. $A=I_2$ is a perfectly legal response table with two positive
eigenvalues. Neither positivity statement follows just from merging.

**Finite raw-table corollary: no separate growth test (not yet
Lean-checked).** Let $A$ be a nonzero symmetric entrywise nonnegative
compatibility matrix with exactly one positive eigenvalue. Let $M,N$
be entrywise nonnegative and satisfy $M^\top A=AN$. Then $E(Mh)\le E(h)$
for every centered finite list of nonnegative records whose initial and
$M$-updated pairings, including diagonals, are positive. In particular,
neither a lower bound on row sums nor an orbit-growth hypothesis is
needed. This is about raw records with fixed coefficients.

To see this, use the domain $x\ge0$ with $b(x,x)>0$. The chart above
extends to this domain: $s(x)>0$ by nonnegativity and the positive
diagonal, and $b(x,x)>0$ forces $\|u(x)\|<1$. Thus all pairings in the
domain are positive and (1) still holds. Set $M_\varepsilon=M+\varepsilon I$
and $N_\varepsilon=N+\varepsilon I$ for $0<\varepsilon<1$. These preserve
the domain and satisfy the same adjoint relation. Any length-$j$ word in
them sends $x$ to a record at least $\varepsilon^j x$ entrywise and of
$\ell^1$ norm at most $L^j\|x\|_1$ for a fixed $L\ge1$. Pairings between
steps $j,k$ are therefore bounded below by $\varepsilon^{j+k}$ times the
initial pairing and above by a fixed constant times $L^{j+k}$. The
reverse-insertion proposition applies at each $\varepsilon$. Now send
$\varepsilon$ to zero in $E(M_\varepsilon h)$, where the assumed endpoint
pairings are positive. No positivity along the original unperturbed
alternating orbit is required.

The inertia test characterizes positivity of the raw energy on all
positive records; the adjoint identity is a sufficient insertion test,
not asserted necessary. For a smaller admissible domain this argument
requires permission to use its ambient nonnegative table, or closure
under the regularized maps. It says nothing about strict contraction or
the selected experiment test.

## 2. Exact test and sharp constants (stronger, separate result)

Assume now that $A$ has order $k\ge2$, is nonsingular and has the
inertia above. The future cone $\mathscr C$ is the component of
$b(x,x)>0$ containing the strictly positive records. The pair $(s,su)$
identifies it with $\{(s,z):s>\|z\|\}$. Let $M$ be nonnegative,
preserving strictly positive records and of rank at least two.
A rank-one insertion gives a constant normalized report and both
output energies zero; it is excluded below.

For the experiment test draw a strictly positive prior $x$ in the
simplex from a fixed law. A channel gives a posterior $p$ of conditional
mean $x$. Let $H$ be a difference of two such laws of $(x,p)$ and put
$$
 G(H)=\iint \ell\!\left(\frac{b(p,p')}{b(x,x')}\right)dH(x,p)dH(x',p'),
 \quad \ell(z)=z\log z,\quad\ell(0)=0.
$$
Assume integrability of $|\log b(x,x')|$ for independent priors.
The insertion replaces $x,p$ by their normalized images and changes
the conditional report mass by $|Mp|_1/|Mx|_1$ where $|\cdot|_1$ denotes
the sum of coordinates. Do **not** reweight the external choice of $x$.
Discard zero-mass reports. Write $G_M$ for the resulting test. In
expressions involving arbitrary insertions we also require integrability
of the output log compatibility. Finite positive records and finitely
supported strictly positive priors already suffice for every sharpness
and unboundedness statement.

**Theorem.** The following are equivalent.

1. $E(Mh)\le C E(h)$ with a finite constant.
2. $G_M\le C G$ with a finite constant at a **single** fixed strictly
   positive prior, the same for all pairs of channels at that prior.
3. Such a bound holds uniformly for all random prior laws.
4. $M\mathscr C\subseteq\mathscr C$.
5. For some $c>0$, $M^\top A M-cA\succeq0$.

Under these conditions all eigenvalues of
$B=A^{-1}M^\top A M$ are nonnegative real. Write them in decreasing
order **with algebraic multiplicity**, $\rho=\lambda_1\ge\lambda_2
\ge\cdots\ge0$, with $\rho>0$. Put $q=\lambda_2/\rho$.
The exact suprema of the *energy ratios* are
$$
 \boxed{\quad C_{\rm rec}=q,\qquad
 C_{\rm exp}(x)=q^2\,\frac{\rho\, b(x,x)}{b(Mx,Mx)},\qquad
 C_{\rm exp,uniform}=q^2.\quad}                                    \tag{2}
$$
The middle constant is at most the last. A nonnegative reverse insertion
as in §1 is sufficient, not required. Nonnegativity of $M$ alone is
not sufficient even at a single prior: take
$A=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ and
$M=\operatorname{diag}(1,1/4)$. The vector $(-1/4,1)$ is future
timelike but its image has negative square. The conclusion is
unbounded amplification on *ordinary positive* records and channels,
not permission to query negative records.

The finite cone and projective geometry have classical antecedents:
see [Hildebrand on positive maps of second-order cones](https://doi.org/10.1080/03081080701251280)
and [Lim on Hilbert's projective metric](https://www.sciencedirect.com/science/article/pii/S0024379507000183).
The claim to check here concerns the signed record and likelihood
energies and their different tensor orders. We do not assert priority.

### 2.1. Three feature spaces

Use real symmetric tensors with their Euclidean inner products. A
future point has coordinates $(s,su)$ as above. In addition to (1),
consider the two lifts
$$
\begin{array}{c|c|c}
        &\text{feature of a point}&\text{allowed signed sums}\\ \hline
 L_1 & (u^{\otimes j}/\sqrt j)_{j\ge1} & \sum c_i=0\\
 L_2 & (s u^{\otimes j}/\sqrt{j(j-1)})_{j\ge2} & \sum c_i x_i=0\\
 L_0 & (u^{\otimes j}/s)_{j\ge0} & \text{unrestricted}.
\end{array}                                                       \tag{3}
$$
These are maps into Hilbert direct sums. The respective squared norms
of signed sums are the energies with kernels $-\log b$, $\ell(b)$,
and $1/b$. The second identity follows by dropping the separate log
scales and the linear term, since the vector sum is zero. The series
for $L_2$ converges even at unit norm. Let $T_i$ denote substitution
$x\mapsto Mx$ on the indicated *sums*. Whenever there is a bounded
ratio the corresponding operator is well defined on the quotient
and extends by continuity.

At any one strictly positive prior $x$, *every* finite vector relation
$\sum c_i p_i=0$ between positive simplex points can be realized, up
to a common small positive multiplier, as a difference of two
experiments. Use the positive and negative parts and complete both
with the same residual atom to obtain mean $x$. General positive
rays reduce to simplex points by absorbing their scales into $c_i$.
The input energy is then the $L_2$ energy divided by $b(x,x)$.
The output energy is that of $T_2$ divided by $b(Mx,Mx)$, with the
same multiplier squared. Indeed all single-argument logarithms cancel
by the zero vector sum; the mass tilt cancels the scales outside the
logarithm. This proves the fixed-prior reduction without changing
priors to approximate an extremizer.

For a finite mixture of priors $x_i$, write $h_i$ for the signed
posterior law at $x_i$ times its prior probability. Its energy is
$$
 \left\|\sum_i L_2(h_i)\otimes L_0(x_i)\right\|^2,                 \tag{4}
$$
and substitution acts by $T_2\otimes T_0$. Here $L_2(h_i)$ means
linear extension. Conversely arbitrary finitely many relations at
arbitrary positive priors are simultaneously realizable by choosing
one sufficiently small multiplier. In particular tensor products
with arbitrary signed prior combinations are allowed. The uniform
supremum is therefore the product of the two squared operator norms.
For general laws first restrict to priors with all coordinates
bounded below. The same identity follows by bounded integration,
including boundary reports by continuity of $L_2$. Remove the cutoff
in the original entropy integrals by domination: conditional on the
two priors the nonnegative likelihood has mean one and is bounded
by $\max A_{ij}/b(x,x')$. Its negative entropy part is bounded by
$1/e$; the positive part is integrable by the log hypothesis. Apply
the same argument to the output. These cutoffs are taken in the
original public prior, even if two transformed priors coincide.

### 2.2. Why a test on positive records forces the full cone

In the chart $s=1$ the positive orthant projects to a nonempty open
subset $U$ of the unit ball. On this subset write
$M(1,u)=(d(u),P(u))$, with $d,P$ affine, $d>0$, and $F=P/d$.
Every vector in the respective direct sum gives, by pairing with
$L_i(1,u)$, a real analytic function of $u$ in the entire open ball:
the homogeneous series converges normally on each smaller ball
(and on its complexification). The allowed signed sums over $U$
span densely. In fact an annihilator gives a constant for $L_1$, an
affine function for $L_2$ (use an affine basis in $U$), or zero for
$L_0$. Analytic uniqueness and the missing low powers imply that
every homogeneous coefficient vanishes.

Suppose $T_i$ is bounded, $i=1$ or $2$. Test its adjoint against the
degree $j$ monomial $(v\cdot u)^j$ with $\|v\|=1$, $j\ge i$.
This testing vector has norm at most $j$. Consequently on $U$
$$
 d(u)^{i-1}(v\cdot F(u))^j=f_j(u)+r_j(u),                           \tag{5}
$$
where $f_j$ is given by an input vector of norm at most
$j\|T_i\|$ and $r_j$ is a polynomial of degree $<i$. Indeed the
difference annihilates the allowed relations. Evaluate at one
point or an affine basis in $U$: $r_j$ is $O(j)$ at each fixed
point of the ball. Multiply by $d^{j+1-i}$ and use analytic
uniqueness. This extends the cleared identity to the ball **without
assuming that $F$ extends**. At each point with $d\ne0$, take
$j$-th roots and then let $j\to\infty$. This gives
$|v\cdot P|\le |d|$ there and by continuity everywhere. A zero of
$d$ inside the ball would force every affine component of $P$ to
vanish on the same hyperplane, a rank-one map. Thus $d>0$.
If $\|P\|=d$ at an interior point, some affine function
$d-v\cdot P\ge0$ vanishes there, hence everywhere, contradicting
strictness on $U$. This proves condition 4. The argument works with
$U$ replaced by *any nonempty open subpatch*, even a small one
around the specified positive prior.

When $M$ does preserve the future cone and a bound is known on it,
the full-cone norm is also sharp on positive records. One way to
see this rigorously is to form the substitution on the entire ball;
its vectors restricted to $U$ span densely as just proved, for all
three lifts. No literal queries outside the positive orthant are
needed.

### 2.3. Computing the norms, including a boundary Perron ray

The future cone is self-dual in the pairing $b$, by Euclidean
Cauchy in the displayed chart. Thus $N=A^{-1}M^\top A$ also preserves
the closed future cone. If $M$ has rank at least two and preserves
the open cone, $N$ preserves the open cone as well. Indeed the only
obstruction is $Mz=0$ for a nonzero future null vector $z$. But then
the whole range of $N$ on the open cone lies in the single future
ray perpendicular to $z$, impossible at this rank. In particular
$B=NM$ preserves the open cone.

Suppose first that there is a future timelike eigenvector $e$ of
$B$, normalized by $b(e,e)=1$, with eigenvalue $\rho$.
Then $\rho=b(Me,Me)>0$ and $e'=Me/\sqrt\rho$ is a future unit
vector. Use the chart at $e$ on the input and that at $e'$ on the
output. These changes of chart preserve each signed norm because
all three pairing expressions are intrinsic. In the two charts
$$
 (s,su)\longmapsto(\sqrt\rho\,s,\sqrt\rho\,s\,D u),
 \qquad \|D\|\le1.                                               \tag{6}
$$
The upper-right block vanishes by $Be=\rho e$, and the norm
bound follows from cone preservation. In particular
$B=\rho\,\operatorname{diag}(1,D^\top D)$ in the input chart, so
$\rho$ is the spectral radius, $q=\|D\|^2$, and one may take
$c=\rho$ in condition 5. By (3), degree $j$ is acted on by
$D^{\otimes j}$ times respectively $1,\sqrt\rho,1/\sqrt\rho$.
The exact squared norms, by density, are
$$
       \|T_1\|^2=q,\qquad \|T_2\|^2=\rho q^2,\qquad
       \|T_0\|^2=1/\rho.                                         \tag{7}
$$
This includes a timelike eigenvector on the *coordinate* boundary
and a repeated top eigenvalue.

For the general case choose any future unit $a$ and regularize
$M_\epsilon=M+\epsilon a b(a,\cdot)$, $\epsilon>0$. Both this map
and its $b$-adjoint take every nonzero closed future vector into the
open cone. Their product $B_\epsilon$ has a future timelike
eigenvector: normalize by the first coordinate in the chart at $a$
and apply the closed-ball fixed point theorem. Thus all its
eigenvalues are nonnegative real by (6). By continuity the same
holds for $B$, and the ordered eigenvalues converge. Their top
limit $\rho$ is positive: $Ba$ is timelike so $Ba-ca$ is future
for some $c>0$. Iteration precludes nilpotence. Passing to limits
gives $M^\top AM-\rho A\succeq0$ and the three upper bounds (7),
first on finite sums. Conversely condition 5 implies 4 by connectedness
and the positive image of a strictly positive record.

If normalized eigenvectors of the regularized products converge
along a subsequence to a null ray $z$ in the compact chart, then
$Bz=\rho z$. Its left eigenvector $z^\top A$ is nonzero and
annihilates $z$, so the algebraic multiplicity of $\rho$ is at
least two. For example, for a simple eigenvalue the left kernel
has codimension-one annihilator equal to the image of $B-\rho I$;
a right eigenvector there would give a Jordan chain. Hence $q=1$.

For sharpness at such a ray take $x=z+\epsilon a$, $v=a$, and let
$$
 d(x,v)=\frac{b(x,v)^2-b(x,x)b(v,v)}{b(x,x)^2}.
$$
The squared norm of $[x+tv]-[x]$ for $L_1$ is
$t^2d(x,v)+O(t^3)$. That of
$([x+tv]+[x-tv])/2-[x]$ for $L_2$ is
$t^4 b(x,x)d(x,v)^2/2+O(t^5)$. This follows by expanding the two
kernels at $x$; in the second expansion the mixed degree $(2,2)$
coefficient of $\ell(1+c(u+w)+euw)$ is $(e-c^2)^2/2$.
Now $b(Mz,Mv)=\rho b(z,v)>0$, $b(Mz,Mz)=0$. Thus as
$\epsilon\downarrow0$ the ratio $b(Mx,Mx)/b(x,x)$ tends to
$\rho$ and $d(Mx,Mv)/d(x,v)$ tends to one. First letting $t\to0$
and then $\epsilon\downarrow0$ gives the three lower bounds (7),
using a single point for $L_0$. Density in §2.2 brings the bounds
back to ordinary positive records. This also covers reducible and
nondiagonalizable cases and proves (2).

## 3. SAT: strict in every direction, but no uniform gap

Write $a,b\in(0,1]$ for the independent survival probabilities on
the two sides of the variable. The raw retained masses after
rejecting simultaneous warnings are
$$
    x(a,b)=(a-ab,\ b-ab,\ ab)^\top.
$$
The first coordinate means no warning on side one but a warning
on side two; the second is its reverse, the third is free. Pair
two records **across opposite signs**. Adding an independent pair
of survival factors $u,v\in(0,1]$ has the following matrices:
$$
 A=\begin{pmatrix}0&1&1\\1&0&1\\1&1&1\end{pmatrix},
 \qquad M_{u,v}=\begin{pmatrix}u&0&u(1-v)\\0&v&v(1-u)\\0&0&uv\end{pmatrix},
 \qquad N=M_{v,u}.                                               \tag{8}
$$
In particular
$$
 \begin{aligned}
 x(a,b)^\top A x(c,f)&=af+bc-abcf,\\
 M_{u,v}x(a,b)&=x(ua,vb),\\
 M_{u,v}^\top A&=AM_{v,u},\\
 N M_{u,v}&=M_{uv,uv}.
 \end{aligned}
$$
The first formula is exactly `Field.join 1`, the second `Field.step`
in [Record.lean](../../../../lean/lean-4.34.1/Response/SATModel/Record.lean). Compatibility
is positive since $af+bc-abcf\ge af>0$, including records with
some zero coordinates. These records stay in the same domain after
any sequence of insertions. The eigenvalues of $A$ are
$-1,1-\sqrt2,1+\sqrt2$. Thus §1 also implies `Field.contraction`. Its
[Lean proof](../../../../lean/lean-4.34.1/Response/SATModel/Gram.lean) now uses just the
rank-one loss in the chart; neither §1 nor §2 is required. The three eigenvalues of $NM$ are $uv,uv,(uv)^2$.
The repeated top eigenvalue gives norm one. Its timelike vector
$(1,1,0)/\sqrt2$ is on the coordinate boundary, not the null cone.

**An additional obstruction for the averaged operator.** In
[REAL-GRID §2](REAL-GRID.md) set
$h_p=([1-p,1]+[1,1-p]-2[1,1])/\sqrt2$ for $0<p<1$. Their closed span
identifies with the real moment space, with kernel $-\log(1-pq)$.
Let $S_{u,v}$ be insertion on record differences, and let
$K$ be the Gram operator on the moment space of the map
$h\mapsto E S_{u,v}h$ for **any** law on $(0,1]^2$. Then
$$
  0\le K\le I,\qquad 1\text{ belongs to the essential spectrum of }K.
                                                                    \tag{9}
$$
If $\Pr(uv<1)>0$, then $\langle h,Kh\rangle<\|h\|^2$ for every
nonzero $h$, so $K^n h\to0$ for each $h$ although $\|K^n\|=1$ at
every step.

Indeed, boundedness and positivity are §1 and the independent-copy
Gram identity. Fix two independent realizations $(u,v),(u',v')$.
Pair the two shifted copies of $h_p$ using (8). As $p\uparrow1$
the two same-orientation pairings grow as
$-\log(1-p)+O_{u,v,u',v'}(1)$; the two opposite orientations and
all terms involving the base record stay bounded. Thus the pairing
divided by $\|h_p\|^2=-\log(1-p^2)$ tends to one and is bounded in
modulus by one. No uniform lower bound on the random survivals is
needed. By domination the normalized vectors are asymptotically
fixed by $K$ (use $(I-K)^2\preceq I-K$). They converge weakly to
zero by testing against any fixed $h_q$. This is a singular sequence
at one; in particular no finite-dimensional correction removes the
obstruction.

For strictness use the explicit chart in REAL-GRID,
$$
 T=(a-b)/(a+b),\qquad R=ab/(a+b).
$$
At squared norm level insertion multiplies each tensor monomial
containing $m$ size factors $\sqrt2 R$ by $(uv)^m$. The pure size
coordinates of the vector $h_p$, up to nonzero constants, are
$(1-P)^m-1$ for $m\ge1$, $P=p/(2-p)$. They already separate the
closed span. To see this, a linear functional on that span corresponds
to a power series $\sum_{j\ge1}c_j p^j$ of squared norm
$\sum j|c_j|^2$. The pure size functionals span the positive powers
of $P$ by triangularity. These powers in turn approximate every
$p^j$: on the unit disk the image under $P$ is the disk centered
at $1/3$ with radius $2/3$. The inverse $2P/(1+P)$ is analytic
on a larger disk. Approximate its $j$-th power by Taylor polynomials
there, subtract the value at zero, and compose with $P$. The resulting
derivatives converge uniformly on the unit disk, hence in the stated
norm by integration of the squared modulus of the derivative.
Therefore a nonzero vector loses a nonzero pure size term whenever
$uv<1$. Jensen proves strictness for $K$. Strong decay then follows
by spectral calculus, or by density of the range of $I-K$ and
$\|(I-K)K^n\|\to0$.

### What the application actually needs

The SAT selection proof uses the elementary nonexpansion and the
explicit size expansion, not the new sharpness statements. Independent
Poisson half-fields identify the averaged Gram with the differential;
the merge rule does not by itself do that. The uniform contraction
used for selection is on a **weighted response** after the additional
warning-pair map and a localized prior bound. Replacing this step with
a strict gap for $K$ would contradict (9). The entropy of a SAT clause,
the raw variable pairing here, the sign of the full posterior functional,
and the transfer to the finite formula are separate claims. The finite
formula is not a tree of independent records.

# Will one common insertion amplify a difference?

Fix all other inputs to a local response. If the two records see
**different** backgrounds, this test is not yet applicable. First find
a common comparison or condition on a shared background.

## 1. What to extract from a problem

The [merge rule](../qrs.pdf#page=2)
gives a nonnegative matrix $M$. A **column** is a vector of raw masses;
column $i$ of $M$ gives the output on a unit input of type $i$. It is
the raw column $Mz$ that composes across responses. In addition to $M$
one must specify how two records are joined: write $A,C$ for the input
and output symmetric compatibility tables, respectively, and
$b_A(z,w)=z^\top A w$. These tables and the comparison below are **not**
consequences of merging.

Choose the observable before doing the matrix test.

* **Record difference.** For coefficients $c_i$ of sum zero, use the
  quadratic form of $-\log b_A(z_i,z_j)$ on the list. Keep $c_i$
  unchanged and compare with $-\log b_C(Mz_i,Mz_j)$. Require positive
  input diagonals and positive chart scales. This is the comparison
  actually used in the scalar SAT insertion.
* **Difference of experiments.** Compare two distributions of posterior
  columns $z_i$ with the same conditional mean $x$ within each prior
  label; $c_i$ is their signed weight difference, including the label
  probability. Thus $\sum_{i:\,g_i=g}c_i z_i=0$ for each label $g$.
  The kernel is $\ell(b_A(z_i,z_j)/b_A(x_{g_i},x_{g_j}))$,
  $\ell(u)=u\log u$ and $\ell(0)=0$. The prior must have positive
  self-compatibility. Zero posterior compatibility is allowed.
  Write $s(z)=\mathbf1^\top Mz$. Replace both prior and posterior by
  their normalized images and replace $c_i$ by
  $c_i s(z_i)/s(x_{g_i})$, dropping zero-weight reports. The prior
  **label** probabilities do not change. This is selection within each
  label, not tilting the external mixture of labels.

## 2. A finite matrix certificate

Pull the output table back to the input alphabet. Look for a positive
number $r$ and an anchor $e$ such that
$$
 B=M^\top C M/r,\qquad
 B-A\succeq0,\qquad (Be)(Be)^\top-B\succeq0.                    \tag{1}
$$
Check quadratic forms on **signed** vectors, not entrywise inequalities.
A normalized anchor with $e^\top B e=1$ reduces the last test to
nonpositivity on the $B$-orthogonal complement of $e$. A larger positive
anchor can also work. For records check $b_B(z_i,e)>0$.
For the selected comparison the finite Lean interface requires
nonnegative columns and nonnegative input posterior diagonals.

Why both tests? At scale $z^\top Be$ the output has a set of Gram
coordinates whose pairwise products are given by the last positive
matrix in (1). To recover the input, append coordinates with Gram
matrix $B-A$. The update deletes these coordinates. In the log expansion
the deleted tensor coordinates contribute **squares**, not errors to
estimate. For experiments the cancellation uses the first vector
moment, and the projection acts in the prior factor as well.
See the [proof and exact scope](../../sat3/attachments/model/GRAM-PROJECTION.md).

| Given | Call in `Response.QRS.Gram` | Conclusion |
|---|---|---|
| (1), finite record list | [raw_response](../../../lean/lean-4.34.1/Response/QRS/Gram/Insertion.lean) | The raw quadratic form does not increase. |
| Nonnegative masses with conditional mean $x$ and $s(x)>0$ | [response_balance](../../../lean/lean-4.34.1/Response/QRS/Gram/Insertion.lean) | Updated conditional weights sum to one and have the updated prior as barycentre. No Gram test needed. |
| (1), finite calibrated list | [response_energy](../../../lean/lean-4.34.1/Response/QRS/Gram/Insertion.lean) | The selected output quadratic form lies between zero and the input value. |

No strict contraction factor follows. When a test fails, distinguish
*failure at one proposed scale* from *failure at every scale*.

### Can any positive scale work?

Put $P=M^\top C M$ and $A[z]=z^\top A z$, with the same convention
for $P$. If $A$ takes both signs, its positive and negative directions
give the upper and lower limits, respectively:
$
 L=\sup_{A[z]<0}\frac{P[z]}{A[z]},\qquad
 U=\inf_{A[z]>0}\frac{P[z]}{A[z]}.
$
First test $P[z]\ge0$ whenever $A[z]=0$. If this fails, no scale
works. If it passes, $L,U$ are finite and $L\le U$. The **exact**
set of allowed scales for the PSD difference in (1) is
$[L,U]\cap(0,\infty)$. The null test alone does not force $U>0$:
$P=0$ and $P=-A$ both pass it.

Why is the interval ordered? Take $A[y]>0>A[z]$. The two roots of
$A[y+tz]=0$ have opposite signs. Give them probabilities that make
$\mathbb E t=0$. Their product is $A[y]/A[z]$, so
$\mathbb E t^2=-A[y]/A[z]$. Thus
$0\le\mathbb E P[y+tz]=P[y]-P[z]A[y]/A[z]$, which orders every
lower candidate against every upper candidate. No inverse matrix
or nonsingularity is needed.

A useful shortcut when $A$ has a positive vector and $P$ has a
negative vector: a positive scale exists **iff**
$A[z]\ge0\Rightarrow P[z]\ge0$ for every signed vector. Indeed the
negative witness then makes $L>0$. This tests the **order** only.
It does not remove the last geometric test or any record conditions.
See [Scale.lean](../../../lean/lean-4.34.1/Response/QRS/Gram/Scale.lean):
`order_iff`, `positive_iff`, `step_iff`.

### Which comparisons force the matrix test?

On finite alphabets, an arbitrary finite amplification factor buys
nothing under the following nondegeneracy conditions. Start with
symmetric $A,C$, a nonnegative response $M$, a terminal guard
$ss^\top-C\succeq0$, and one strictly positive probability vector $x$.
Assume $A[x],P[x],s^\top Mx>0$, that $P=M^\top CM$ has a negative
direction, and $A[y]\ge0$ for strictly positive probability vectors.
Then these are equivalent:

1. There is a finite bound for the raw comparison on all finite centered
   lists of positive columns with positive input diagonal and terminal
   orientation.
2. There is a finite bound for all pairs of finite experiments at **that
   one prior** $x$, using positive posterior columns. Each law has
   barycentre $x$; its record weights are multiplied by
   $\mathbf1^\top Mz_i/\mathbf1^\top Mx$, and its new prior is
   $Mx/(\mathbf1^\top Mx)$.
3. There is a positive scale for the PSD difference.

A successful test gives bound **one**. This is not a test of a single
pair of experiments: their finite support size has no fixed cap.
An arbitrary measure, the rank-one exception and spectral reformulations
are outside these finite Lean declarations.
[CalibratedConverse.lean](../../../lean/lean-4.34.1/Response/QRS/Gram/CalibratedConverse.lean):
`Probe.raw_iff_trials`, `Probe.trials_iff_step`, `Probe.Trials.raw`.

**When $C$ has irrelevant directions.** Check only $P=M^\top CM$.
At one strictly positive prior $x$ with $P[x]>0$ and $P[y]\ge0$
for all strictly positive probability columns, either test below
is equivalent to $ss^\top-P\succeq0$, $s=Px/\sqrt{P[x]}$:

* For each positive $y$ with $P[y], b_P(y,x)>0$, check
  $b_P(y,x)^2\ge P[x]P[y]$.
* Check nonnegative output energy for every pair of experiments at $x$
  with **at most four** distinct positive probability columns in their
  combined support. Selection uses exactly the weights above.

This replaces the ambient guard, **not** the comparison on all finite
list sizes. Raw orientation becomes $b_P(y,x)>0$. A bounded experiment
comparison at $x$ now gives factor one at every strictly positive prior
$y$ with $A[y]>0$, under the input and nondegeneracy conditions above.
[Why four?](../../sat3/attachments/model/GRAM-PROJECTION.md#test-only-reachable-outputs-two-records-or-four-columns)
· [Observable](../../../lean/lean-4.34.1/Response/QRS/Gram/Observable.lean): `Probe.output_pair_iff`,
`Probe.Pair.iff_step`, `Probe.OutputFour.iff_step`, `Probe.OutputFour.contracts`.

### A whole path: check geometry only at the end

Suppose the stored comparison is needed **after** several insertions,
not at each intermediate report. Test only
$$
 M_i^\top A_iM_i-r_i A_{i-1}\succeq0,\quad r_i>0
 \quad\text{at each step},\qquad ss^\top-A_k\succeq0
 \quad\text{once at the end}.                                    \tag{1a}
$$
The last test permits **any** linear scale $s$ on the final alphabet;
it does not need to be the image of a chosen anchor. There is no need
to test an intermediate chart. For two steps $M,N$ of rates $r,t$
and tables $A,B,C$ the total difference is
$$
 (NM)^\top C(NM)-trA
   = M^\top(N^\top C N-tB)M+t(M^\top B M-rA).
$$
Both terms are positive semidefinite. By induction $L=M_k\cdots M_1$
has rate $R=\prod r_i$. Its normalized pullback has guard
$L^\top s/\sqrt R$, by congruence. Adding its difference from $A_0$
even gives a guard for $A_0$ itself.

For raw comparison, require centered coefficients, positive input
diagonals and $s^\top Lz_i>0$ at each actual output. For selected
comparison, require the original conditional calibration, nonnegative
columns and response, nonnegative posterior diagonals and positive
prior diagonals at the input. Use **one** relative weight
$\mathbf1^\top Lz_i/\mathbf1^\top Lx_{g_i}$. This really is the
product of the conditional weights: at each step the normalization
from the preceding step cancels; a killed row stays killed. No
intermediate prior is needed as an extra hypothesis. A path with
different matrices on different records is not a common insertion.

[Chain.lean](../../../lean/lean-4.34.1/Response/QRS/Gram/Chain.lean):
`(h.comp k).raw` and `(h.comp k).selected` use a pair of
`Step` proofs and the terminal `Guard`. The normalization and
weight identities are `Step.update_comp` and `Step.weights_comp`.
The scales in (1a) are comparison units, **not** survival probabilities.

## 3. Two states: read off two numbers

Order the states **hard, free**. Reject only a hard/hard pair. Use the
same compatibility on both sides. In the column convention of §1 let
$$
 A=C=\begin{pmatrix}0&1\\1&1\end{pmatrix},\qquad
 M=\begin{pmatrix}a&b\\c&d\end{pmatrix}\ge0,\qquad ad\ne bc.
$$
Here $a,c$ are the hard input's surviving hard and free masses, $b,d$
the free input's. No probability normalization is needed to test (1).
The exact criterion for the existence of (1) is
$$
               d-c/2\ge0,\qquad d+2b-a-c/2\ge0.                  \tag{2}
$$

**Derivation.** Write $X=z_{\rm free}$ and
$Y=z_{\rm free}+2z_{\rm hard}$. The diagonal pairing is $XY$. In
these coordinates $M$ acts by
$$
 N=\begin{pmatrix} l&p\\m&q\end{pmatrix}
   =\begin{pmatrix}d-c/2&c/2\\d+2b-a-c/2&a+c/2\end{pmatrix}.
$$
Thus (2) simply means **both coordinate rays are preserved inside
the nonnegative quadrant**. As $p,q\ge0$, the only entries to inspect
are $l,m$. A chain of such insertions passes by matrix multiplication.

If (2) holds take $r=lq+mp>0$ (the difference $lq-mp$ is $ad-bc$).
The pulled-back diagonal minus $rXY$ is $lmX^2+pqY^2$.
The free anchor $e=(0,1)^\top$ works: $b_B(e,e)\ge1$ and
$b_B(z,z)b_B(e,e)\le b_B(z,e)^2$ by the two-variable square identity
for the form $XY$. Conversely, if $l<0$, take $(X,Y)=(p,-l)$;
if $m<0$, take $(X,Y)=(q,-m)$. Either has $XY>0$ but zero output
pairing, impossible under the first PSD test. These are signed tests;
they need not be physical reports.

**Use in Lean.** Import [BinaryCall](../../../lean/lean-4.34.1/Response/QRS/Gram/BinaryCall.lean).
Obtain `h : Binary.Test (Binary.table a b c d)` by
`(Binary.test_iff ha hc hd hdet).mpr ⟨h₁,h₂⟩`, where the last two
inequalities are written $c/2\le d$ and $a+c/2\le d+2b$.
Call `h.raw` on a centered list with positive free mass, or
`h.selected` on calibrated experiments whose priors have positive
free mass. Both calls take the actual nonnegative table and records;
neither needs an eigenvalue calculation.

[Binary.test_iff](../../../lean/lean-4.34.1/Response/QRS/Gram/Binary.lean) proves equivalence
to the *matrix certificate* using the free anchor. The broader
[necessity theorem](../../sat3/attachments/model/GRAM-PROJECTION.md#5-is-this-just-a-sufficient-test-a-one-line-of-records-converse)
has the finite Lean version in §2. Its comparison concerns all
finite centered lists or all finite calibrated experiments,
not just two tested samples. If $ad=bc$, do not reject an insertion
using (2): an output of rank one may collapse all differences.

## 4. What goes wrong on the smallest alphabet

Exchange the two states, **without** exchanging the rule that rejects
hard/hard. This $M$ is a permutation; it merges linearly and preserves
all masses. Yet $d-c/2=-1/2$ and both energies can increase. On a
one-letter alphabet raw log costs split into one-end terms, and the
posterior is fixed, so neither failure can occur there.

* For a record with hard probability $u$, write $z(u)=(u,1-u)^\top$.
  Use coefficients $(1,-1)$ on $z(1/4),z(1/2)$. The raw energy goes
  from $\log(49/45)$ to $\log(25/21)$.
* At hard prior $u=1/3$, compare **full revelation** (posteriors
  $z(1),z(0)$ with probabilities $u,1-u$) against **no revelation**
  (posterior $z(u)$). The three signed weights are $u,1-u,-1$.
  Retained masses are all one, so the selection factors are one.
  Both experiments now share the new prior $z(2/3)$, not $z(1/3)$.
  Their selected energy increases from
  $\log(8/9)-\tfrac12\log(2/3)$ to
  $\log(5/9)-\tfrac45\log(1/3)$.
  Multiplying the difference by ten and exponentiating reduces the
  strict sign to $(5/9)^{10}(2/3)^5>(8/9)^{10}(1/3)^8$.

[Exchange.lean](../../../lean/lean-4.34.1/Response/QRS/Gram/Exchange.lean) verifies both
strict inequalities on the actual kernels, including calibration and
the unchanged weight factors. They are not inferred from test failure.

## 5. Where it actually saved a proof

For the three-state SAT survival insertion the two positive survival
factors are $u,v$. The **opposite-sign** table, not the binary table
of §3, satisfies
$$
 M^\top A M/(uv)-A=(1-uv)e_{\rm free}e_{\rm free}^\top .
$$
The [actual proof](../../../lean/lean-4.34.1/Response/SATModel/Gram.lean) already has
coordinates for quantitative estimates. Hence `energy_project`
uses [log_project](../../../lean/lean-4.34.1/Response/QRS/Gram/Projection.lean) directly,
discarding the single coordinate
$\sqrt{2(1-uv)}\,\mathrm{size}$. Then `contraction` cancels the
constant log scale on a centered list. This removes the need to
construct a reverse insertion, bound growth along its iterates, and
iterate Cauchy–Schwarz. It does **not** establish a uniform spectral
gap or handle a clause with a fresh random third input.

# The moving 3-SAT bound from the scalar Gram arm

This is a shorter verification of [XIV, inequality (7)](TWO-POLE-BARRIER.md#3-extra-arms-and-one-common-supremum).
It uses the scalar inverse cap instead of an extra-list inverse moment
below the grid, and replaces the second arm approximation by the one already
proved for the [scalar equation](../model/REAL-GRID.md). The only extra
compression, from 84 atoms to 11, is checked by the same Gram identity.

[Run the check](gram_rows.py) in this directory with Python 3.10 or newer:
**python3 -I -B gram_rows.py**. It reads the two literal tables in
[real-grid.py](../model/real-grid.py) without executing that program.
It uses only integer and rational arithmetic and the standard library.
[The Lean proof](../../../../lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) establishes
`Frame.verified_prices` directly for a calibrated disclosure at the selected
prior with $\kappa\le .74$. There is **no numerical test left as a hypothesis**.
The [Gram proxy](../../../../lean/lean-4.34.1/Response/SAT/GMini.lean),
[price comparison](../../../../lean/lean-4.34.1/Response/SAT/GCharges.lean),
[uniform and tail bounds](../../../../lean/lean-4.34.1/Response/SAT/GZMass.lean),
[scalar interpolation](../../../../lean/lean-4.34.1/Response/SAT/GCell.lean) and
[right-side interpolation](../../../../lean/lean-4.34.1/Response/SAT/GHorner.lean) are verified
together by the kernel via the diagonal version in §5. Neither Python
program is assumed correct in the proof.

## 1. One response pays for every pair of scale factors

For independent arm survivals $a,b\in(0,1]$ and scales $r,D\in(0,1]$
the scalar query in XIV is
$$
 Z(r,D)= E\frac{\sqrt{rD}\,ab}{ra+Db-rDab}.                             \tag{1}
$$
Its arguments may be arbitrarily small. We need a single error charge
uniform in **both**.

Hold $b$ fixed and write $p=1-a$, $y=Db$. This is the average of
$\sqrt{rD}\,b(1-p)/[y+r(1-y)(1-p)]$ in $p$. Expanding the fractional-linear response gives endpoint denominators $y+r(1-y)$ and $y$. The gain is
$$
 \frac{\sqrt{rD}\, b}{y+2r(1-y)}\le\sqrt b\le1                         \tag{2}
$$
since the denominator is at least $\max(y,r)$. The scalar multiplier
does not require the readout to be a posterior. Equivalently, expand
the fraction in $p$ and apply Cauchy–Schwarz with weights $1/j$.
Thus replacing each arm by another at distance $\delta$ in the
scalar norm $\sum_{j\ge1}(E p^j-E\tilde p^j)^2/j=\delta^2$ changes
(1) by at most $2\delta$, by separate replacement.

The scalar calculation gives distance at most $7.1\cdot10^{-6}$ to
its 84-atom table, uniformly on the selected box
([formal input](../../../../lean/lean-4.34.1/Response/SATModel/UniformArm.lean)).
The eleven atoms in this check have survivals $R^i$ for $R=31/32$.
The integer test gives squared distance to that table below
$6.352\cdot10^{-11}<(8\cdot10^{-6})^2$. Charge $3.02\cdot10^{-5}$
to (1). There is no new approximation of a compound Poisson law.

For the check, let $\nu_i$ be the signed difference of atom weights.
The squared distance is
$$
 \sum_{i,j}\nu_i\nu_j[-\log(R^i+R^j-R^{i+j})].
$$
At $i\le j$ the bracket is
$i\log(32/31)-\log(1+(1-R^i)R^{j-i})$. Each logarithm of $1\le x\le2$
is evaluated as twice the odd series at $(x-1)/(x+1)$ through power 47.
The omission is at most $2\cdot 3^{-49}/(1-1/9)$. At denominator $10^{22}$
the initial truncation loses one unit, the error in each odd power is
at most four units by the recurrence $e_{k+2}\le e_k/9+2+1$, and
each summand after division loses at most nine units in total. This
costs less than $10^{-18}$ per logarithm. Multiply by $861$ for the
bracket and by four for the total variation squared.

Also $Z(r,D)\le.142$ for the **true** arms. Indeed expansion as a
geometric series gives
$$
 Z(r,D)=\sum_{k\ge0} E[\sqrt r\,a(1-ra)^k]\,
                            E[\sqrt D\,b(1-Db)^k].
$$
By Cauchy–Schwarz it suffices to bound $Z(r,r)$, increasing in $r$
by (1). At $(1,1)$ the query is the mean free probability, equal by
symmetry and stationarity to $1-2c_1<.142$. No contraction theorem
for a binomial thinning operator is needed.

## 2. Interpolation shared by all the queries

The argument applies to any positive kernel which, as a function of
one variable at a time, has the form
$f(u)=\sqrt u/(A+Bu)$ with $A,B\ge0$, not both zero.
Use endpoints $u_0=x_0^2$, $u_1=x_1^2$ with $0<x_0<x_1$ and write
$u=x^2=\theta_0 u_0+\theta_1 u_1$ as a convex combination. Interpolate
with weights
$$
 \omega_i=\frac{\theta_i x_i}{\bar x},\qquad
 \bar x=\theta_0 x_0+\theta_1 x_1.
$$
They do not depend on the kernel or change under common scaling of
the three arguments. Write $J=\sum_i\omega_i f(u_i)$. Cauchy–Schwarz on the
left and concavity of $v\mapsto v/(A+Bv)$ on the right give
$$
 \frac{\bar x^2}{A+Bu}
 \le \bar x J=\sum_i\theta_i\frac{x_i^2}{A+Bx_i^2}
 \le \frac{x^2}{A+Bu}.
$$
Thus $J/f(u)$ lies between $\bar x/x$ and $x/\bar x$.
For $x_0=(31/32)x_1$ the variance
$x^2-\bar x^2=\theta_0\theta_1(x_1-x_0)^2$
is at most $\bar x^2/(4\cdot31^2)$. Put $\delta=1-\bar x/x$.
The relative error is therefore at most
$$
 \frac{\delta}{1-\delta}=\frac{x}{\bar x}-1
 \le \frac{1}{8\cdot31^2}
 \le \frac{\sigma}{4},\qquad \sigma=.065^2/8.                         \tag{3}
$$

Each integrand of (1) has this form, up to a positive constant, in
either variable. Thus the absolute error per interpolated argument for
$Z$ is at most $.142\,\sigma/4$. The same applies to any shifted
$Z(cr,eD)$, $0<c,e\le1$, and to $Z(c,erD)$. The weights are shared,
so signs and sums can be combined at the nodes.

For the right side in XIV take $H(D)=\sqrt D h(1-D)$, where $h$ is its
degree-399 polynomial with nonnegative coefficients. For $D=u$,
$$
 \sum_i\omega_i H(u_i)-H(u)
 \le \sigma x_1\left[\tfrac14 h(1-u_0)+x_1^4 h''(1-u_0)\right].         \tag{4}
$$
Indeed $\sum_i\omega_i H(u_i)=\sum_i\theta_i u_i h(1-u_i)/\bar x$.
The constant term in expansion at $1-u$ costs at most
$x_1h(1-u_0)\delta/(1-\delta)$. The linear term is nonpositive
since $\sum_i\theta_i u_i(u_i-u)\ge0$. For the rest use the upper
remainder $\tfrac12 h''(1-u_0)(u_i-u)^2$, immediate for each monomial.
The variance is at most $(u_1-u_0)^2/4$ and
$x_1^2(u_1-u_0)^2/(8x_0)\le x_1^5\sigma$ by
$(1-R^2)^2/R\le8\sigma$.

## 3. Finite check of XIV (7)

Retain $g,h,\alpha,\beta,T$ and $F_i$ of XIV. Use the nodes
$r=R^{2i}$, $D=R^{2j}$ for $0\le i\le201$, $0\le j\le73$, and
the boundary $r=1$ through $j=274$.

**Below the $D$ grid, do not split the lists.** Use the arm order
of [the actual row](BARRIER.md#12-a-single-scalar-row), so $D$ is on
the first arm. Its denominator is at least $b$, and the bracket is at
most $1.9+.073\cdot .9<1.97$. For $Y=\sqrt{AB}/b$, calibration and
independence of the two arms give
$$
 E Y^2 = E[a/b] \le E[1/(1-X)]\le5.
$$
Indeed $X=(1-b)a/(b+a-ab)$ has the fixed-point law, and
$1/(1-X)=1-a+a/b$. Hence $Y\le 1+Y^2/4$ gives $E Y\le2.25$;
the check verifies $12.80036\cdot1.97\cdot2.25<60<1.954h(1-R^{146})$.
All coefficients of $h$ are nonnegative. This [scalar estimate](../../../../lean/lean-4.34.1/Response/SAT/GFlatCap.lean)
and [its use on the actual field](../../../../lean/lean-4.34.1/Response/SAT/GTwoArms.lean)
do not require any negative moments of a reweighted arm.

Below the other cutoff, both discounted brackets are at most $1.97$:
each lens is convex, so $g(p)\le1+.9p$ and likewise for $q$; use
$p+q\le1$ and $B\ge0$. Thus the single-list sum and two-list boundary
terms are below $.30$ by $2\cdot12.80036\cdot1.97\cdot.31 R^{201-73}<.30$.
Every node maximum used in the check exceeds $.30$.

As in XIV, every field is a signed linear combination of queries (1).
The coefficient sums in absolute value are below 17 and 93 for
$F_0,F_1$, respectively, including the rate. The check forms the
combination with rational weights, using $Z(cr,eD)/\sqrt{ce}$ as
basis. For a pair of exponents $a,b$ of the auxiliary atoms the
reciprocal integrand in this basis is
$$
 c R^{i-j-b}+e R^{j-i-a}-ce R^{i+j}.
$$
Floor all three terms at denominator $10^{10}$. Subtract one unit
from their signed sum for a lower bound, or add two for an upper
bound. The lower bound is checked positive (at fixed $i-j$ the
largest subtraction occurs at $i+j=|i-j|$). Divide in the direction
required by the coefficient sign, sum with exact rational coefficients
and round the field upward to denominator $10^{10}$. The upper and
lower polynomial evaluations use directed Horner arithmetic as in XIV.

Use $p_0=3.02\cdot10^{-5}+.142\sigma/4$ and
$p_1=p_0+.142\sigma/4$. At each $D$ node take a maximum of the
single-list **sum at the same $r$ node**, and for the double-list
term the larger of the maximum over $r$ nodes and the suffix maximum
of $F_1(1,v)$ for nodes $v\le D$. This uses the boundary reduction
of XIV §3. For $v=sD$, hold $s$ fixed during the $D$ interpolation,
then interpolate $v$ at the endpoints if needed. Thus (3) and the arm
replacement together cost at most
$$
 17p_0+T(93+17)p_1+93T^2p_1.
$$
For each adjacent pair of $D$ nodes use the smaller remaining margin
and deduct $1.954$ times (4). The least margin is greater than $.00315$
(interval 28, numbering from zero), proving (7). This proof does not
change the threshold or the earlier archived numerical checks.

## 4. Where the machine proof meets this check

[The selected-prior price theorem](../../../../lean/lean-4.34.1/Response/SAT/GTailCap.lean)
uses the selected scalar density and law, not a generic orbit hypothesis.
For any calibrated disclosure with $\kappa\le .74$, this intermediate lemma takes two
comparison inputs: the reference test `Green.Tested` and the
moving test `MovingGrid`. Both are about the **scalar prior only**.
[The first](../../../../lean/lean-4.34.1/Response/SAT/GReference.lean) and
[the second](../../../../lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) are now supplied
in Lean. This proves the stated price comparison, not by itself the
subsequent stationary sign estimate or the random formula theorem.
Write $C_i(s,r)$ for the unscaled costs in `MovingGrid`. The first argument of
`panelCost`'s scale pair acts on the $D$ arm, the second on the
discounted arm. Thus $C_i(s,r)=F_i(r,sD)/(12.80036\sqrt D)$; the same auxiliary scale
is used on both
single-list terms. Positivity and $e^{.74/2}-1\le .44774$ allow the
deterministic upper multipliers in that test.

[The 400 exact denominators](../../../../lean/lean-4.34.1/Response/SAT/GBox.lean)
are positive chords between the enclosing integer orbit anchors,
including the first anchor itself. There is an easier tail check
than the sharper one in §3. At $D\le .01$ sum the 400 terms of
$h(.99)$, rounding each **down** to a multiple of $10^{-4}$. The Lean
kernel checks that this sum is at least $29.5$, sufficient since
$1.954\cdot29.5>12.80036\cdot1.97\cdot2.25$. Thus `MovingGrid` only
needs $.01<D\le 1$, covered by §3 since $(31/32)^{146}<.01$.

## 5. A smaller finite certificate: move along the common diagonal

[The independent integer implementation](gram_diagonal.py) keeps the
same $N=201$, $L=73$, the same eleven atoms, and the same error charges.
It reduces the 22,270,171 direct atom-pair evaluations (including the
separate boundary list) to 724,427 coefficient-pair evaluations. This
counts atom pairs, not machine operations: each new pair uses **two**
divisions and five polynomial coefficients. The saving is in the
number of distinct terms needed for formal verification.

Let $R=31/32$, $h=\min(i,j)$, $I=i-h$, $J=j-h$, $z=R^{2h}$.
For table exponents $a,b$, write $A=R^{2I+a}$, $B=R^{2J+b}$.
With $0<c,e\le1$, a panel atom after cancelling its common $z$ is
$$
 \frac{M}{1-qz},\qquad
 M=\frac{R^{I+J+a+b}}{cA+eB},\qquad
 q=\frac{cAeB}{cA+eB}.
$$
In particular $2cAeB\le cA+eB$ gives $0\le qz\le1/2$. Expand through
degree three, bounding the coefficient of $(qz)^4$ by $1$ from below
and $2$ from above, since it is precisely $(1-qz)^{-1}$.
Use scale $S=10^9$ for $M,q,z$. For a positive multiplier use the
integer floor plus one for all three and the upper polynomial. For a
negative multiplier use floors and the lower polynomial. Monotonicity
of each polynomial on the nonnegative axis suffices even if an upper
rounding moves outside the original domain. Only **identical** kernels
may be combined before selecting the sign.

The five coefficients at $I,J$ are independent of $h$. Sum them once
over the atom pairs with their exact integer masses and then combine
the panels separately for each sign. Only two quartic evaluations and
a signed sum remain per grid node. Round the signed upper bound upward
to units of $10^{-10}$. With the same unit for both directions of the
Horner check, the least remaining margin is greater than $.00308737$
(again cell 28). The original direct check in §3 is unchanged.

For the formal route, start at [the 275 diagonal indices](../../../../lean/lean-4.34.1/Response/SAT/GDiagonal.lean).
[Radial reduction](../../../../lean/lean-4.34.1/Response/SAT/GRange.lean) and
[node interpolation](../../../../lean/lean-4.34.1/Response/SAT/GNodes.lean) handle the auxiliary
scale and the common moving boundary. The [cell margins](../../../../lean/lean-4.34.1/Response/SAT/GMargin.lean)
use the same two interpolation weights for both sides of the comparison.
[The final step](../../../../lean/lean-4.34.1/Response/SAT/GCertifiedGrid.lean) proves `actual_grid`
for any boxed fixed point in the stated rate range, then `selected_grid` by
specialization. It uses the compressed bounds of this section, not the
direct enumeration of §3.

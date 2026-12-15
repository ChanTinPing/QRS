# Two strict sides of the random 3-SAT threshold

This note proves two **transfers**. It does not identify the scalar zero
or prove the planting estimate. The [Lean entry](../../../../lean/lean-4.34.1/Response/SATModel/Strict.lean)
is §5 below. All logarithms are natural.

## 1. Statements and conventions

There are $n>0$ names. A literal is an independent uniform name and fair bit;
it is true when the assignment has that bit. First take $m$ independent
ordered triples of literals, including repetitions. Let $L_m$ be the least
possible number of violations and $e_n(b)=E L_{\mathrm{Pois}(bn)}/n$.

A trial is a law $P$ of $X$ on $[0,1)$ with $E(1-X)^{-1}<\infty$.
Put $d=3b/2$. Each of $A,D$ is a product of independent $1-X_iY_i$
over an independent Poisson list of mean $d$, with all entries iid of
law $P$. Define
$$
 W=A+D-AD,\qquad U=(1-A)D/W,\qquad
 C(P)=-E\log(1-XYZ),\quad V_d(P)=-E\log W.                  \tag{1}
$$
The three inputs in $C$ are fresh and independent.

* If $b<8$ and $e_n(b)\to0$, then for every $m/n\to a\in[0,b)$
  the SAT probability tends to one.
* Suppose $b\ge0$, $EX>0$, $U\sim P$, and $V_d(P)=2bC(P)$.
  For every $m/n\to a>b$, there are $r,k>0$ such that eventually
  $\Pr(L_m\le rn)\le e^{-kn}$.

Both transfers apply also to iid triples of **distinct** names, and to
sampling different unordered signed clauses without replacement; a fixed
prefactor is allowed in the second estimate. Nothing here settles the
probability of SAT at equality.

## 2. Erasure cost, summed over the clock

A partial assignment may erase names, satisfying every clause that
touches an erased name. Let $p_j(k)$ be the probability of success with
at most $j$ erasures over $k$ tests. For a fixed name, split an ordinary
test into three filters $X,Y,Z$. The base filter $X$ imposes only clauses
avoiding this name. The other two impose only touching clauses, evaluated
after the name is set to 0 or to 1 respectively. **At most one filter is
nontrivial** for each actual clause, including repetitions.

Write $U_k$ for the family after $k$ base filters starting with the
budget-$j$ domain; $Y_k,Z_k$ here denote the accumulated extension filters
on that same prefix. For a family $U$, let $q_r^Y(U)$ be the probability of
extinction after $r$ independent $Y$ filters, counting the empty starting
family as extinct. For any nonnegative $f$,
$$
 \sum_{k=0}^M E\!\left[f(U_k)
  1_{\{U_k\cap Y_k=\varnothing\}}1_{\{U_k\cap Z_k=\varnothing\}}\right]
 \le \sum_{k=0}^M E[f(U_k)q_M^Y(U_k)q_M^Z(U_k)].              \tag{2}
$$
Indeed the price $f(U)q_r^Y(U\cap V)q_r^Z(U\cap W)$ gains the
sum of the two separate extension increments plus their nonnegative
cross term when both independent lists advance to $r+1$.
Let $B_{r,k}$ be the price after averaging $k$ fresh base steps.
The expectation after one **actual** test applied before this price is
at most $B_{r,k+1}+B_{r+1,k}-B_{r,k}$, since at most one filter acts.
Induct on $M$, summing this inequality for $0\le k\le M$; the base
difference telescopes. This is [clock_exchange](../../../../lean/lean-4.34.1/Response/SATModel/Exchange.lean).
No claim of independence conditional on the actual base history is used.

For a filter $H$, write $H$ also for its averaging operator and
$h_H=H1_{\emptyset}-1_{\emptyset}$. On a nonempty family put $x$ equal
to the fraction of all signed literals **off the distinguished name**
which are false on every member (denominator $2n$).
Then $h_X=x^3$ and $h_Y\le(x+1/n)^3-x^3$. Thus
$n z h_Y\le9(h_X+z^3+1/n)$ for $0\le z\le1$. It also holds for the
empty family. Put
$$
 R_Y=1+\sum_{j<M}Y^j h_X,\qquad \sum_{i<k}X^i R_Y\le k+M.    \tag{3}
$$
The second relation follows by commuting independent lists and
telescoping the $X$ hazards. If $M\le8n$, on a nonempty family
$U$ set $q=q_M^Y(U)$ and sum the hazard inequality over these $M$
short steps with $z=\sqrt q/16$. This gives $nq^{3/2}\le4096 R_Y(U)$.
Since $q$ only increases on subfamilies, another application of (3)
gives $u n q^{3/2}(X^u1_{\mathrm{live}})(U)\le4096(M+u)$.
For $u=t^3\le8n$ and $f=X^u1_{\mathrm{live}}$, split at
$t\sqrt q=1$. In both ranges $t\sqrt q f\le65536$, so
$nt f q^2\le 2^{28}R_Y$. The same reasoning with $Z$ and (2)–(3)
bounds the left side of (2) by $10^{10}/t$ for $t\ge1$.
See [two_extensions](../../../../lean/lean-4.34.1/Response/SATModel/Risk.lean).

If the prefix fails at budget $j$ but survives $t^3$ more clauses at
budget $j+1$, **each** of the $j+1$ erased names of any witness is
chargeable. Restoring just that name leaves the base alive through the
suffix, yet neither extension of the prefix is possible. Summing (2)
over names and paying for the shifted clock yields, for
$D_j=\sum_{k\le M}p_j(k)$,
$$
 t(j+1)(D_{j+1}-D_j-t^3)\le10^{10}n .
$$
Choosing $t=\lceil(n/(j+1))^{1/4}\rceil$ for $j<n$ and summing gives
$D_r-D_0\le40000000032\,n^{3/4}r^{1/4}$.
For $\epsilon=E L_M/n\le1$, erase one name per failed clause and
apply Markov at $r=\lfloor n\sqrt\epsilon\rfloor$. Monotonicity of
$p_j$ between $m$ and $M$ then gives
$$
 \frac{M-m}{n}\Pr(L_m>0)
 \le 8\sqrt\epsilon+40000000032\,\epsilon^{1/8}.                \tag{4}
$$
This is [dilute](../../../../lean/lean-4.34.1/Response/SATModel/Transfer.lean).
The [one-clause bound](../../../../lean/lean-4.34.1/Response/SATModel/Clock.lean)
$|E L_i-E L_j|\le |i-j|$ and the Poisson variance imply that
$\epsilon\to0$ at $M=\lfloor bn\rfloor$ whenever $e_n(b)\to0$.

## 3. An upper trial using just one bit per signed name

Here $a\ge0$ is an arbitrary tested density. Fix $0<q<1$.
Alongside a deterministic integer cost $H$ on assignments, use a mask
of active literals, each charging one violation if false. Masks have
independent bits with inactive probabilities $A_i$. If $L(S)$ is the
optimum with mask $S$, the pressure is
$\log E_S(1-q)^{L(S)}$. Reweight masks in proportion to their contribution
to this expectation. On a reweighted row $s$ let $f(s,i)$ indicate that
**all** old minimizers falsify literal $i$. Write
$x_i=E_s f(s,i)$ and $y_{ijk}=E_s f(s,i)f(s,j)f(s,k)$.
Adding the clause $(i,j,k)$ costs exactly $-\log(1-q y_{ijk})$ in pressure.
A cue at $i$ with independent activation probability $XY$ (for new
samples $X,Y\sim P$) costs at most $-\log(1-qXY x_i)$: an already
active bit is not charged twice.

For any nonnegative literal weights $v_i$, $r\ge0$, and integer $s\ge0$,
$$
 E_{ijk}v_iv_jv_k y_{ijk}^s-3r^2 E_i v_i x_i^s+2r^3\ge0.       \tag{5}
$$
At $s=0$ this is $(u-r)^2(u+2r)\ge0$ for $u=Ev$. In the induction
replace $v_i$ by $v_i f(s',i)$ and average a common row $s'$.
This keeps arbitrary dependence inside a row and permits repeated
literal slots. With $v_i=1$, $r=c_s=EX^s$, multiply (5) by $q^s/s$
and sum over $s\ge1$. The pressure after inserting a real clause with
probability $1/3$ (blank otherwise) is at most that after a random
cue plus $2C(P)/3$, in expectation. The real and cue operators commute
because the first acts on $H$ and the second on the inactive probabilities.
Exchange $3m$ steps starting at $H=0$ and no active bits.
See [Cube](../../../../lean/lean-4.34.1/Response/SATModel/Cube.lean) and
[Roll](../../../../lean/lean-4.34.1/Response/SATModel/Roll.lean).

The real endpoint has a binomial number $J$ of clauses with
$E J=m$ and $\operatorname{Var}(J)=2m/3$, hence a mean optimum within
$\sqrt{2m/3}$ of $E L_m$. At the cue endpoint a variable contributes
$\log(1-q(1-A_+)(1-A_-))$. Its signs share a clock:
$$
 E A_+^j A_-^k
 =\left(1+\frac{E(1-XY)^j+E(1-XY)^k-2}{2n}\right)^{3m}.
$$
For $m/n\to a$, this converges to the product of the two Poisson-arm
moments with parameter $3a/2$. Truncate the positive logarithmic price
series at any fixed $K$. The pressure comparison gives
$$
 (-\log(1-q))\liminf E L_m/n
 \ge\sum_{j=1}^K q^j b_j(3a/2)^2/j-2aC(P),
 \qquad b_j(d)=E(1-A)^j .
$$
If $V_{3a/2}(P)>2a C(P)$ one can first choose $K$, then $q<1$,
to make this strictly positive. No uniform comparison of entire mask
laws as $q\uparrow1$ is needed. See [Duo](../../../../lean/lean-4.34.1/Response/SATModel/Duo.lean)
and [Trial](../../../../lean/lean-4.34.1/Response/SATModel/Trial.lean).

## 4. An exact increment instead of following a branch

Keep the same $P$ and let $B$ be an independent new batch of rate
$h\ge0$. The product $DB$ is the arm at $d+h$. Replacing one arm costs
$-\log(1-U(1-B))$ by (1). Expand the logarithms and use
$x^2-y^2=2y(x-y)+(x-y)^2$:
$$
 V_{d+h}(P)-V_d(P)=
 2\sum_{j\ge1}\frac{E U^j\, b_j(h)}{j}
 +\sum_{j\ge1}\frac{(b_j(d+h)-b_j(d))^2}{j}.                   \tag{6}
$$
These series are justified by $E(1-X)^{-1}<\infty$, whence
$E A^{-1}<\infty$ and both the old and mixed site probabilities are
at least $A$. At a stationary zero $E U^j=c_j$; retaining only a
single warning in the new batch gives $b_j(h)\ge h e^{-h}c_j^2$.
As $C(P)=\sum c_j^3/j>0$, the site gain strictly exceeds the edge
fee $(4h/3)C(P)$ for $0<h\le1/4$. Thus §3 applies just above the
zero, and monotonicity in the number of clauses gives a linear
expected minimum at **every** strictly larger density.
See [ArmGain](../../../../lean/lean-4.34.1/Response/SATModel/ArmGain.lean).

## 5. Model transfer and scope

An optimum changes by at most one per replaced clause. The finite
product pressure bound of [SATGraph](../../../../lean/lean-4.34.1/Response/SATGraph/Pressure.lean)
therefore yields $\Pr(L_m\le rn)\le \exp(-2r^2 n/D)$ whenever
$E L_m\ge2rn$ and $m\le D n$. For $n\ge216$ and $27m\le n^2$,
the probability of conditioning to proper clauses, with or without
requiring distinct unordered signed triples, is at least $\exp(-8D)$:
each next step loses at most $3/n$ to repeated names and at most
$1/n$ to a previous key. Each proper key has six equally likely
orderings, so uniform conditioning gives precisely the stated models.
See [Proper](../../../../lean/lean-4.34.1/Response/SATModel/Proper.lean)
and [Concentration](../../../../lean/lean-4.34.1/Response/SATModel/Concentration.lean).

The Lean statements are `Response.SATModel.strict_lower`,
`Response.SATModel.ZeroAt.strict_upper` and
`Response.SATModel.strict_sides`. The first needs zero boundary
energy, the second a regular nonzero stationary zero, and the last
both. This does not substitute a numerical check for either hypothesis.

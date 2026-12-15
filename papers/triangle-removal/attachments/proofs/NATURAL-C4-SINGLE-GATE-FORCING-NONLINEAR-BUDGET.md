# Natural C4 self-return: exact single-gate closure and nonlinear budget

Private JSP-000960. This replaces the growing list $F$ in the
marginal evolution scaffold 6c857b85 by one fixed gate. The algebra
and the distinct-root nonlinear budget below do not assume a uniform
true-to-private root ratio. The genuine *linear* connected-source
comparison is the remaining input; the natural coefficient is not
claimed here.

## 1. Exact one-gate law, including different times

Fix a planted triangle $T=\{a,b,c\}$ (letters denote its resource
edges). Write $r_a(t)$ for the genuine unconstrained survival,
$L_a(t)=r_{a,-T}(t)$ for genuine survival with its type disabled
globally, $m_a(t)$ for the ungated independent-occurrence profile,
and $M_a(t)=m_{a,\mathrm{parent}=T}(t)$ for the private profile
omitting that type at its *current root* only. The symbols $L,M$
in this section depend on $T$.
Use the same raw clocks in the enabled and disabled worlds other
than $T$, and condition on that mark being $s$. The two worlds
agree until $s$. If $T$ cannot fire at $s$ in the disabled
world, the worlds continue to agree. If it can fire, the enabled
world deletes $a$ at $s$, while in the disabled world its
subsequent survival is an ordinary event. Thus for $a\in T$
$$
 L_a(t)-r_a(t)=\int_0^t
  \Pr_{-T}(a\text{ survives to }t,\ b,c\text{ survive to }s)\,ds .
 \tag{1}
$$
Requiring $a$ through $t$, not merely through $s$, is essential.
If $a$ survives through $t$ in the disabled world, it was
certainly available at $s$. Endpoint ties have probability zero.

Let $\Theta_{a,T}(t,s)$ denote the mixed joint probability in
(1) minus $L_a(t)L_b(s)L_c(s)$, and put
$E_{a,T}(t)=\int_0^t\Theta_{a,T}(t,s)\,ds$.
Writing $I_a^M=\int_0^t M_bM_c$, $z_a=r_a/m_a-1$ and
$Z_a= L_a/M_a-1$, the exact single-gate relation is
$$
 Z_a-z_a=\frac{E_{a,T}}{m_a}
  +\frac{1+Z_a}{1-I_a^M}
       \int_0^t M_b M_c\,(Z_b+Z_c+Z_bZ_c)(s)\,ds .     \tag{2}
$$
This is just $L_a(1-I_a^M)=r_a+E_{a,T}
   +L_a\int_0^t(L_bL_c-M_bM_c)$, divided by $m_a$.
The only denominator is the private $1-I_a^M\ge1-P/h$.
One does not divide by $1-\int L_bL_c$, or declare $1+Z_a$
bounded. The terms with that factor expanded into $Z_a(t)$
are genuinely nonlinear; each has distinct resource indices.

With $\Theta_T(t,t)=\Theta_{a,T}(t,t)$ (independent of $a$),
the real drift is $\dot r_e=-\sum_{T\ni e}(\prod_{a\in T}L_a+
\Theta_T)$, and the private drift is
$\dot m_e=-\sum_{T\ni e}\prod M_a$. In normalized time
$U=-\log Q(t)$ this yields the exact normalized marginal equation
$$
 \frac{dz_e}{dU}=-\sum_{T\ni e}
   \frac{\prod_{a\in T}M_a}{h Q(t)^2m_e}
    \bigl[(1+Z_e)(1+Z_f)(1+Z_g)-(1+z_e)\bigr]
  -\sum_{T\ni e}\frac{\Theta_T(t,t)}{hQ(t)^2m_e}.    \tag{3}
$$
The diagonal zeroth-order $z_e$ cancels on writing $Z=z+(Z-z)$.
The coefficients of $z_f,z_g$ in the main drift are precisely
a deterministic resource kernel, with weight $1/h\,[1+O(P/\sqrt h)]$
on each ordered adjacent resource pair; the two resources determine
their common triangle uniquely. Its negative ordered evolution
has $\ell^1,\ell^\infty$ norms $P$ by the time-dependent star
projector argument. This formulation never requests $r_{a,-F-T}$
with a growing $F$ and never substitutes global gate removal
for the local private parent omission.

## 2. Nonlinear terms: a simultaneous first-violation count

The useful random bound, uniformly for choices of the times below,
is
$$
 \frac1h\sum_{T\subset H}\left[
   \sum_{\{a,b\}\subset T}|Z_a(t_a) Z_b(t_b)|
                    +|Z_a(t_a)Z_b(t_b)Z_c(t_c)|\right]\le Pn
 \quad\text{with probability }1-o(1).                \tag{4}
$$
Here and below $P$ can be enlarged by a fixed log power to
convert an annealed bound into high probability. This is not a
uniform statement for arbitrary deterministic hosts with comparable
degree/codegree. Its proof uses the good stopped actual-prefix
spread, paying all extra edges in the same annealed geometry.

For a fixed gated root $a$ in $T$, run its private local-omission
query and stop at either the first repeated actual triangle type
(including eager reads) or the first read of $T$ below the
omitted root occurrence. Prior to this it couples exactly to the
physical globally-$T$-disabled query: on first reads the private
variables can be used as the real raw variables. Hence
$$
   |Z_a(t)|\le (C/Q(t))\,\Pr(\text{its violation by horizon }t\mid H).
 \tag{5}
$$
The violation event can be dominated by its horizon-1 experiment:
root candidates of a shorter run, in priority order, are a prefix
of the same run until the first success, and all their descendant
deadlines are their parent's marks. We may also bound the
normalizer in (5) by $C/Q(1)$. Conditional on $H$, products of
the right-hand side are realized using independent private arrays
for **distinct** initial roots; this is not a multiplication of
annealed one-extra probabilities.

Enroll all three planted seed edges before the scans, and record
all other actual prefix edges encountered as in 04384d10. The
before-violation histories of the private scans are exact *stopped
physical scans* on the independent arrays; if a scan would read
the suppressed $T$, stop before that raw read. Hence the
bounded-path, two-extra geometric witness applies to their joint
event. It bounds its annealed mass over labelled planted triangles
by $O(n^3p^5 h^C)$. The inverse normalizers in (5), and the
factor $1/h$ in (4), cost at most another fixed power of $h$,
so this is $n^{1/2+O(\epsilon)}=o(n)$ for a sufficiently thin
fixed handoff. In applying the witness proof one keeps actual array
indices: different arrays can use the same geometry but have
different clocks; within each array, before its stop, candidate
types have not repeated. All required ancestral paths have been
completed or begun before their designated stop. Histories with
no violation give no contribution.

With just one extra, its type classification is particularly
simple. Two new labels of different ordinary seed colours have
at most one ordinary common neighbour, the intersection of their
seed endpoints; same-colour labels have common neighbours only
in that colour. If the extra joins a new label to an initial
endpoint of its own seed, any common neighbours are still in its
colour. If it joins to the third initial vertex, the ordinary
common neighbours can only be one or both endpoints of its own
seed. One gives a two-colour anchor path; both give the four
labels of the tetrahedron. An extra between initial labels
cannot occur because all three initial edges are planted. Later
children born on the extra edge attach an ordinary tree.
Accordingly, the only one-extra geometries allowing violations
from two distinct starting resources are:
* a two-colour connection between those two resources (no
  incidence cycle), in which both scans must read the disabled
  type $T$ at the opposite root resource; or
* the three enabled faces of the tetrahedron, with the implanted
  $T$ disabled. Its three outside spoke resources form the only
  incidence cycle.

A one-colour wheel, or one-colour tetrahedron, does not give
a violation in any other planted colour. In a two-colour
connection the path is unique, and both scans must invoke each of
its factors to reach the opposite focus resource. Its length
$\ell\ge2$, since the only one-step factor between the two
planted adjacent resources is the disabled $T$.
Independent-arrays visitation along that specified path is bounded
in either direction by
$$
    \frac{C^\ell (1+S)^\ell}{(\ell-1)!\,h^\ell}\,e^S,
      \qquad S=-\log Q(1).                            \tag{6}
$$
Indeed the first chosen priority requires failure of earlier
off-path candidates at a single-focus root, at cost at most
$C Q(u_1)$; at remaining calls the corresponding factor is
$C Q(u_i)^2$, because the scanner has two focus resources.
The prior private off-path tests are independent once the
selected path clocks are fixed; selected path candidates are
omitted from the failure bound. Their small individual hit
probabilities preserve the private upper envelope; the two
candidate lists at a call omit only their parent. Strictly
decreasing priorities, with $Q(u)^2du=dU/h$, give (6).

For fixed short $\ell$, the total number of such paths closed
by planted $T$ is $O(nh^{\ell+1})$ by the bounded rooted wheel
count. Square (6) because the two root arrays are independent,
then multiply by $1/(hQ(1)^2)=O(1)$; the contribution is
$Pn h^{2-\ell}\le Pn$. A third distinct root cannot violate in
this one-extra component. For all $\ell$ past a sufficiently
large fixed cutoff use at most $(Ch)^\ell$ linked paths at each
of the $O(n^3p^3)$ planted triangles, without the closing gain.
The geometric factor $(C(1+S)^2/h)^\ell$ after squaring (6)
beats the missing polynomial factor for that fixed cutoff.

In the tetrahedron with $T$ disabled, a root first accesses
the core through its own face. Merely visiting that face cannot
repeat a type, since its two new outside resources see the other
two faces in different list slots. Nor has the scan reached
another planted root at that stage. Thus each violating root
uses at least two positive core marks along its own ancestry:
its first face and then one of the other two. Conditions before
this two-step history cost $C Q(u_1)$ and $C Q(u_2)^2$
respectively, as above. The integral is $P h^{-3/2}$.
The $O(nh^3)$ tetrahedral placements therefore contribute
$Pn$ for two independent roots (inverse normalization $Q(1)^{-2}$
and $1/h$) and $Pn/h$ for three. These are the shared-extra
cases; no assertion of independent host edges in them is needed.
This proves (4), also for arbitrary mixed times, by the
horizon-1 domination already noted.

## 3. The remaining linear-source condition is explicit

Let
$$
 W(U)=\frac1h\sum_{T\subset H}\sum_{a\in T}|Z_a(t)-z_a(t)|,\qquad
 \mathcal B(U)=\frac1h\sum_{T,a\in T}|E_{a,T}(t)|/m_a(t).
$$
By (2), $M_bM_c\,ds=O(dU(s)/h)$, the bounded normalized
incidence degrees, and (4),
$$
 W(U)\le\mathcal B(U)
    +\frac{P}{h}\int_0^U
          \{\|z(v)\|_1+W(v)+Pn\}\,dv.                 \tag{7}
$$
Only the linear part is estimated as a small Volterra operator;
the terms containing $Z_a(t)$ times some other $Z_b(s)$
are paid by the independent-root budget (4). From (3), after
extracting the main negative transport, the error in the right
side has $\ell^1$-norm $O(W(U)+Pn)$, apart from the linear
connected source
$\Psi_e(U)=-\sum_{T\ni e}\Theta_T(t,t)/(hQ(t)^2m_e(t))$.

For the **effective** cores, 6c857b85 and 99bf72dd give
$\|\Psi_{\rm eff}(U)\|_1\le Pn e^U$.
The mixed-time effective $\mathcal B$ needs no cancellation:
bound each paired horizon and each third-root horizon by the
largest normalized time $U$ in the previously derived positive
closed-walk calculation. For fixed $t,s$, factor
$Q(t)Q(s)^2$ from the three terminal root occurrences. The
positive trace/short-core budgets as in 6c857b85 give $Pn e^{2U}$
after division by $h$ and these three factors. Now $Q(t)$
cancels $m_a(t)\asymp Q(t)$, and
$Q(s)^2ds=dU(s)/h$. Thus
$$
 \mathcal B_{\rm eff}(U)\le Pn e^{2U}/h\le Pn e^U .
 \tag{8}
$$
For the tetrahedral estimate the same bound holds because the time
simplex is contained in $[0,t]^3$, leaving the actual factors
$Q(t)Q(s)^2$ outside. In particular (8) also covers $t=1$
without multiplying an uncontrolled early-window error by
$1/Q(1)$ before normalization.

If a genuine one-extra marked comparison supplies these two
bounds for $\Psi,\mathcal B$ (or payably small integrated
errors from the effective sources), (7) and the bounded negative
semigroup in (3) give
$\sup_{U\le S}e^{-U}(\|z(U)\|_1+W(U))\le Pn$. To see this,
first divide the two integral inequalities by $e^U$; the
second gives the $W$ bound in terms of itself and $\|z\|$ with
coefficient $P/h$, and substituting it in the first costs at
most another fixed log power before absorbing. At $S$ this
implies $\ell^1$-size $Pn$ for $r-m$ in physical
survival units, hence negligible pairing with $D_e(m)$.
The only new conditional transfer required in this formulation
is for genuine $\Theta$, shared versus independent actual
three-root arrays with one triangle disabled (including mixed
horizons). No closure of that transfer is asserted here.

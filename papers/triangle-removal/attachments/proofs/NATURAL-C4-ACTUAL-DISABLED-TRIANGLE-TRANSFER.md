# Actual three-root disabled-triangle transfer for the natural four-cycle

**Proof for independent review.** This closes the true connected-source
comparison in c70545a5, by using a telescope between *root arrays*, not
by matching every repeated occurrence of a single rooted query. With
the previously reviewed prefix, adjacent and internal contributions it
would give the natural signed terminal four-cycle coefficient $8/3$.
The new comparison is relative to the reachable polynomial thin prefix
and does not assert an equality of whole graph laws.

## 1. Claim and two sharply different effective cores

Use the notation of c70545a5. A triangle $T$ of $H$ is planted but
disabled everywhere; its three resources are roots $a,b,c$.
Allow arbitrary horizons $\mathbf t=(t_a,t_b,t_c)\in[0,1]^3$.
Set
$$
 \Theta_T(\mathbf t)
   =\mathbb E^{\, -T}(F_aF_bF_c\mid H)
       -\prod_x\mathbb E^{\, -T}(F_x\mid H),
$$
where $F_x$ tests survival at its own horizon. There is the following
version of the marked transfer, uniformly for every deterministic
$\mathbf t$:
$$
 \Theta_T(\mathbf t)=
     \sum_{P}\Theta_{T,P}^{\rm cov}(\mathbf t)
       +\sum_{\substack{x\notin T\\K_4(T,x)\subset H}}
             \Theta_{T,x}^{\rm tet}(\mathbf t)
       +R_T(\mathbf t),\qquad
 \mathbb E\!\left[{\bf1}_{\mathcal G}
     \sum_{T\subset H}|R_T(\mathbf t)|\right]
                    \le C n^3p^5 h^C .              \tag{1}
$$
Here $\mathcal G$ is the common through-prefix good event, $p$ the
deterministic cut density, $h=np^2$, and the fixed thin exponent
is chosen after the finite constants in this proof.

A path $P$ joins a specified pair of roots sharing anchor $v$:
its ordinary link word runs between the other two endpoints. It is
simple, and **has at least three steps**. A two-step word through
$x$ together with the planted $T$ is exactly $K_4(T,x)$,
so is never included again as an open path. For $P$ the two
roots use a physically joined incidence-tree core, and the third
root uses a separate occurrence tree. The superscript cov denotes
the full three-product connected difference in that model: because
the third root is independent it equals its survival profile
times the two-root path covariance. The core factors have one raw
coordinate each, and each core-resource outside tree is independent
of the other outside trees. The tetrahedral model has the three
faces other than $T$, one clock per face, and separated outside
trees at its six resources. Its contribution is its full
three-product connected difference (pair terms plus three-root
centered product), not three copies of this difference.

For the comparison itself, make the outside occurrence trees by
omitting the designated core types and $T$ in all their ordinary
candidate sets, routing a core occurrence to the core where
appropriate. These private profiles, even for polynomial-length
simple $P$, satisfy $m_g^{\rm off}/m_g=1+O(P_0/h)$ on the
advanced good host, where $P_0=\mathrm{polylog}(n)$.
Indeed a physical resource belongs to at most two path factors,
or at most two tetrahedral faces after adding back $T$; the
per-row omission is bounded. The finite gated cavity perturbation
from de113b34 §2 therefore applies simultaneously, without a
factor proportional to total path length. The same applies to
the separate third-root tree. The replacement by common
deterministic profiles is paid below at the level of already
connected terms.

## 2. A two-active, one-passive finite telescope

For three actual Boolean raw-clock functions,
$$
 \Theta=\operatorname{Cov}(F_a,F_bF_c)
                      +(\mathbb E F_a)\operatorname{Cov}(F_b,F_c).
 \tag{2}
$$
Apply the raw identity cfbe6b35 (1) to each covariance, using the
same total order by actual raw triangle type. In the first
covariance decompose the product brace as
$$
  \delta(F_b F_c)
       =(\delta F_b)F_c^+ + F_b^-(\delta F_c),
 \tag{3}
$$
where $+$ and $-$ are the two hybrid arrays at the pivot.
In the second covariance realize the positive factor $F_a$ on
a third independent raw array. Each of the resulting summands
consists of two active Boolean differences and one passive
Boolean answer. All terms can use the same depth cutoff; (2)–(3)
are exact on these finite functions. The passive root does not
need a pivotal ancestry, and its positive value can be dropped
when bounding a diagnostic. Its swept trace, however, must be
included in that diagnostic, with whichever fixed array the
formula assigns. There are at most a fixed number of ledgers and
three master arrays, independently of lengths.

In each active brace choose, at a changed call, the first
successful child on the failing side as in 13f6eb08 §3.
The surviving side queries that child unless the candidate is
the pivot itself. This gives a genuinely visited strictly
decreasing path to the pivot, with the same $Q^2$ full-horizon
off-core requirement at ordinary paired child focuses; a root
has one focus and the marked end costs only a bounded loss.
This argument uses no equality between the two horizons or
between the passive and active horizons.

## 3. Clean ownership and exact comparison

Include all three initial vertices and seed edges, even a
passive root not reached by an active ancestry. With at most one
extra, the seed-colour classification in c70545a5 §2 applies.
An active pivot used from two roots forces their incidence
regions to connect. If that connection has two colours only,
there is one oriented simple link path between them; its two
pivot ancestries contain the whole path, ending at its marked
factor or following a common outside attachment. The passive
root has no connection to that component. Its private value
therefore comes from a separate ordinary tree even when its
true raw array is an $X/Y$ hybrid shared by name.
If all three colours connect, the unique core is $K_4(T,x)$
with $T$ off. Two active ancestries need not use all three of
these faces, but they must access the outside label $x$;
the extra geometry is precisely that full four-label support.
At most three cyclic core factors can occur, each of which
is either designated or globally disabled. The independent
ordinary branches have a unique attachment to this core.
A one-colour self cycle has no two-active summand unless another
extra connects it to another colour.

Order effective coordinates by actual type and tie-break
unvisited duplicates. Apply (2)–(3) on every declared core; on a
path the components of the internal joined model are independent
of the third-root tree. On a tetrahedron use all the terms of
(2)–(3) with its common three core factors. The active exterior
pivot is uniquely specified by its attachment and its factor
sequence, or by its core coordinate. Even for the tetrahedron
an exterior ordinary tree attaches only once; two entrances
at distinct resources would require another nonordinary contact.
Thus there is no ambiguity between two polarized paths to the
same pivot, nor an extra coefficient for how many of the
three core faces were used by an active ancestry.

Match the real and declared model ledgers by first-read
compilation exactly as in cfbe6b35 §3. Assign the appropriate
$X,Y$, and independent passive $W$ slots when used, at their
first corresponding type reads. Match an actual core type to
its designated core coordinate, including when one reaches
it through a different incident resource; suppress $T$ in
both laws. All other occurrence identities are inherited from
their unique ordinary branch. A repeated eager type on distinct
outside ordinary focuses would already have all its vertices
enrolled; inside its one ordinary tree it is either the omitted
parent, or gives another incidence connection. Between
different outside attachments it likewise gives another
connection. The only possible cycles of the preplanted
tetrahedron were included by design. Therefore away from a
second-extra diagnostic, the Boolean signs and the extra
passive positive factor match term for term. This is a claim
about visited coordinates in these finitely many ledgers,
not about independence of unread occurrence trees in the
physical actual graph.

Conversely a clean effective marked term on a two-colour
path needs both active ancestries to reach the same
coordinate, so they cover its rooted link path; other active
pairs that try to use a disjoint passive tree contribute zero.
A clean effective tetrahedral marked term needs at least
two of its rooted regions and therefore includes $x$.
If there is a different physical connecting path or
tetrahedron in the matched support, it adds another geometric
extra: two genuinely different anchored paths have an
additional rim edge after merging their endpoint incidences;
in the tetrahedral case its external label is common to
all three seed colours and any other join adds an extra.
In particular, length-two paths must not be present as
alternate owners of a tetrahedron. These are the clean
assignment and reverse assignment for the summands of (2)–(3).
Removing clean indicators now requires an absolute **marked**
remainder on both sides, rather than comparison of bare
failure probabilities.

## 4. The marked two-extra bound with these core shapes

Use the reviewed cut of 397ef0f1 + 13f6eb08, with the following
shape and measure details. There are now $k=3$ planted edges,
a fixed additional passive ledger (or its two hybrid forms),
and the true order is the original real-type order on the active
pivot; none changes the ordinary forest count. A diagnostic
is stopped at its required extra count, and a physical
selected skeleton consists of the two positive pivots, the
ancestries of the finitely many retained extra endpoints
before stop, and its bounded forest branch points. Passive
queries need neither a third marked pivot nor a third
time-constrained path unless a passive ancestry supplies
one of the finitely many retained extra endpoints.
Horizon monotonicity of the absolute upper bound allows all
times to be at most 1. The selected chronology has only a
bounded number of chain breaks (cut also at the tetrahedron's
three fixed faces), so one retains a paired full-horizon
failure factor on each ordinary paid birth except a bounded
number. A shared physical mark is charged once, choosing one
sufficient occurrence of its $X,Y,W$ raw copies; no product
of ancestor-survival factors is extracted just because the
pivot or passive path met several worlds.

On the genuine side, for a fixed cap $B$ on extras the
labelled count is $p^{3+2}h^{m}$ for $m$ paid ordinary
births, times $C^m(m+1)^C$ encodings. The last pivotal
candidate or a cut edge can add a bounded number of
unweighted birth choices and is paid in $h^C$.
There are $(C\log h/h)^m/m!$ retained time volumes, again
up to $h^C$. A $B$-extra tail can sum all $n^3$ real
pivots and apply the stopped $B$-extra count to the finite
set of sweeps. Set $B$ large before choosing the thin
exponent, so $n^3p^{B-2}$ is harmless.

On the effective side preplant the one-extra declared core.
For a simple $L$-step link its $L-1$ new labels add
$2(L-1)+1$ edges beyond $T$; they are supported by the
two marked paths, including at most one marked-end boundary
candidate. For a tetrahedron preplant the one label $x$
and its three spokes. All preplanted labels except at most
a bounded marked-end budget are therefore represented by the
selected positive ancestry routes; preplanting is not a
separate sum over all core choices with an unrelated unmarked
failure probability. Stop the **physical** diagnostic at the
first additional extra (including a nonrequired adjacency
already among planted labels). The static spread template
contains the **entire preplanted core from the start**,
including any suffix not yet queried at the diagnostic.
When a diagnostic edge ends at a far preplanted core label,
charge the new required edge with no new label there. If a
diagnostic endpoint is an as yet unregistered exterior label,
include its selected incoming positive ancestor route in the
same static template together with that full preplanted core.
The core support and this first additional edge are paid by
one annealed stopped spread event, not two sequential
conditional probabilities. Past the diagnostic, use $Ch$
candidate choices only for the retained **noncore** abstract
occurrences, with independent occurrence side lifetimes.
Any still unread core suffix has already been planted, so
its timed occurrences bring no new choice of physical labels;
never count such a suffix by $Ch$ after stopping. A physical
cutoff does not truncate the remaining abstract route witnesses.
The union of the two abstract active routes and the bounded
witness prefixes consists of a bounded number of chains
after cutting the same core/branch incidences as above:
in a path there is no cyclic core, and in a tetrahedron each
positive route can use its three core types at most once
before the pivot, by strict chronology. Multiple visits to
one abstract occurrence from different active/passive
ledgers are charged once. This gives $p^{3+2}h^C$ for each
fixed labelled $T$ for the **annealed** quantity with the
factor ${\bf1}_{\{T\subset H\}}{\bf1}_{\mathcal G}$, after
summing core, marked occurrence, ordinary labels and times.
It is not a bound conditional on $T\subset H$, and it is
not multiplied by an extra core or pivot count.

For completeness the depth cutoff is polynomial as repaired
in 13f6eb08. Take $D=n^\theta$ with fixed small
$0<\theta<1/2$ and then $\epsilon\ll\theta$. A selected
stopped physical support has $O_B(D)$ labels and fits
the stopped spread range $O(\sqrt n\log n)$. On long-line
events use raw chronological volume
$(Ch)^{D/4}/(D/4)!$ *before* any use of regular lifetime
factors. It beats the crude effective candidate multiplicity
$(Ch)^{O(D)}$ as well as the true polynomial pivot count
after the stated order of parameter choice. Thus regular
$Q^2$ factors are only used on shallow full-cover tests,
not on an artificial cutoff answer. Removing the true
endpoint cutoff costs only its long-chain probability.
Removing the effective cutoff for cores of length at most
$2D+O(1)$ costs the same raw tail over its candidate count;
longer path terms have no finite-depth marked term and
their actual effective covariance has the ordinary
time-factorial tail from the exact path expansion, uniformly
in the horizons including the passive factor. This verifies
(1).

## 5. Pay the effective estimates and finish the reduction

On a path, replace its core-omitted off profiles by $m$
*after* cancelling the disjoint prefix terms of the path
covariance. At logarithmic path/arm length cutoff this costs
relative $P_0/h$ times the unsigned connected envelope, by
expanding both its joint and product pieces before taking
absolute values. The same bound applies to the passive
profile. The dropped length tail is inverse polynomial as in
99bf72dd. The effective per-incidence scalar normalizations
for the source at horizons $(t_a,t_b,t_c)$ are consequently
those of 6c857b85 and c70545a5. On a tetrahedron there is no
need to replace the off profiles at all: the finite core
moments have the required envelope whenever all profiles
are $O(Q)$. Namely an enabled-root face attaches to its
own seed and two outside spokes; a root with its face
disabled is independent of the other roots. Thus the
pair connected term uses its two actual faces, and the
three-root centered term uses all three. Expand the
first-eligible winner formula with the threshold of each
observed root set to its own horizon. Dropping eligibility
constraints on other *root* resources leaves their observed
survival factors $Q(t_a)Q(t_b)Q(t_c)$, and the two/three
outside-spoke clock integrals of 6c857b85 §3 with maximum
horizon. This bound applies directly to mixed times and does
not import any fixed-late-window distribution.

At equal time $U$, the edgewise signed effective source has
$\ell^1$ norm $\le P_0 n e^U$, including the $P_0/h$
profile replacement against the unsigned $P_0 n e^{2U}$
envelope. At mixed times $(t,s,s)$ each triangle may be
bounded in absolute value before summing; integration in
$s$ gives $\mathcal B_{\rm eff}(U)\le P_0 n e^{2U}/h$.
These use the planted root edge as a closure of the effective
path and the $1/h$ in normalization, never as a raw clock.
The residual in (1), integrated over normalized time when
used in $\Psi$ or in $\mathcal B$, costs at most another
fixed power of $h$ and $\log n$ (all inverse private tails
are $O(\sqrt h)$). Its expectation is $n^{1/2+O(\epsilon)}$;
for a sufficiently thin fixed cut, Markov gives
$$
 \int_0^S
    \bigl(\|\Psi_{\rm true}(U)-\Psi_{\rm eff}(U)\|_1
          +\mathcal B_{\rm rem}(U)\bigr)dU=o_{\mathbb P}(n).
 \tag{4}
$$
No uniform-in-horizons high-probability claim is obtained
from the pointwise expectation; (4) simply uses integration
before the probability bound.

Finally apply (2)–(3) of c70545a5 with its reviewed nonlinear
budget. If $X(U)=\|z(U)\|_1$ and $Y(U)=\int_0^U W(v)dv$,
the negative semigroup gives
$X(U)\le P_0(ne^U+Y(U)+\text{error})$.
Integrating its inequality (7) gives
$Y(U)\le P_0(ne^U+\text{error}+h^{-1}\int_0^U
 (U-v)X(v)dv)$ after absorbing the $P_0 S/h$ multiple
of $Y$. Here the errors are bounded by the nonnegative
integral in (4). In the weighted maximum $e^{-U}X(U)$
the remaining feedback has norm $P_0/h=o(1)$ (allowing
another fixed log power), because
$\int_0^U(U-v)e^{v-U}dv\le1$. Therefore
$Q(1)\|z(S)\|_1=O_{\mathbb P}(P_0 n)$, and the true
physical marginal difference also has $\ell^1$-size
$O_{\mathbb P}(P_0 n)$. Using the signed uniform gradient
bound from 5fa8862c,
$$
 |J_{\rm self}| \le
       \max_{e\in H}|D_e(m)|\sum_{e\in H}|r_e(1)-m_e(1)|
             = O_{\mathbb P}(P_0 n^{3/2}/\sqrt h)
             =o_{\mathbb P}(n^{3/2}).                 \tag{5}
$$
Combined with the audited prefix and adjacent estimates
and 7b412fcb this gives
$T_{q_*^{\rm act}}(G_*)/[(n)_4p_*^5/8]\to 8/3$ in
probability, contingent on review of this true transfer.

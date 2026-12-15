# Natural centered K23: the true off baseline and the coefficient −6/5

Private JSP-000960 proof for independent review. This finishes the
natural true statistic investigated in c399bd4f and e689cfde.
It does not compute the corresponding law of a static candidate
additionally tilted or conditioned on its four-cycle count.

Put $p_*=(2n)^{-1/2}$, $\widehat q=2e(G_*)/[n(n-1)]$, and
$$
  T_{23}(A;\widehat q)
     =\sum_{u<v} e_3(((A_{ux}-\widehat q)(A_{vx}-\widehat q))_{x\ne u,v}),
     \qquad N_{2,3}=\binom n2\binom{n-2}3 .
$$
The conclusion of the three notes together is
$$
         \frac{T_{23}(A_*;\widehat q)}{N_{2,3}\widehat q^7}
                                \xrightarrow{\mathbb P}-\frac65 .
                                                               \tag{1}
$$
The coefficient comes from the three internal tags around one
shared hidden anchor chord. The task of this note is to rule
out a competing contribution in the true off-baseline.

## 1. One-extra expansion of the actual off means

Use a common actual thin fixed polynomial cut $H$ with density
$p$, $d=np$, $h=np^2$ and $P=\mathrm{polylog}(n)$.
For each $K_{2,3}$ copy $F$, the off query disables all its
five-label internal triangle types, as in c399bd4f. Let $m_e$
be the regular private profile of the unmodified continuation,
$B_e=m_e-p_*$ off the diagonal, and
$\Delta_e=r_e-m_e$ the true-minus-private single-root difference,
with missing edges assigned zero in $r,m$. For this chosen
sufficiently thin cut the already closed C4 single-gate theorem
d36ef907 gives $\sum_{e\in H}|\Delta_e|\le Pn$ in probability.
There is no change to the deterministic small cut used by that
proof apart from choosing its fixed exponent below the additional
finite bounds below.

Expand six signs in the off moment into each required positive
set $S$ of $k\le6$ rim edges, enroll all five original labels,
and charge a missing positive edge by its literal centering
factor $p_*$. A $2$-extra marked/stopped term of expected size
$p^{k+2}h^C$ including the required pins therefore costs
$$
     O\!\left(\sum_{k=1}^6 n^5p_*^{6-k}p^{k+2}h^C\right)
                       =n^{1+O(\epsilon)}=o(n^{3/2}) .          \tag{2}
$$
The thin fixed $\epsilon$ is chosen after the finite number of
queries, side gates and exponent budgets. None of the
$p^{k+2}$ bounds is conditional on the required pins already
being present: it is the annealed bound with their indicator.

For the product of genuine off marginals, follow the 7b412fcb
argument. In the absence of another extra, a single-root
actual/cover mismatch requires a cycle in that root's incidence
component. With one exterior extra, a single-color core can
contain such a cycle but cannot at the same time join a second
rim color. Indeed two different ordinary seed colors share only
their common initial endpoint; an extra between differently
colored new labels has at most that common neighbor. If one
endpoint of the extra is an initial vertex outside the other
endpoint's ordinary seed, only the two seed endpoints could
be common neighbors. Having both would require the three
initial seed edges forming a triangle, impossible in the rim
graph. Any new common neighbor born later on the extra is
an ordinary child. The first possible extra can instead be
internal, but all its internal types are suppressed in the off
query. In the **natural** query an internal chord admits
the common-anchor star of up to three factors with distinct rim
leaves, or a tip-pair chord admits two such factors, still a tree.
A boundary edge missing from the required subset does not
make an internal triangle on its own. Consequently enabling/
disabling the internal types cannot change the genuine-minus-
private *single-root mismatch* at one-extra order.

These are geometrical criteria for combining the independent
actual and private comparison ledgers before conditioning, not
conditional independence assertions on the no-defect event.
Terms containing two single-root discrepancies, or a single
one with a changed internal tag already present, cost (2).
For the private product itself the deterministic finite-gate
bound is $P q_0/h$ per present changed resource.
A nonzero change requires an internal tag with at least one
initial chord on top of the required rim edges. Expanding
the other signs in absolute value gives per positive term
$$
      (P/h)\,q_0^k p_*^{6-k} p^{k+1}
            \le Pp_*^7/\sqrt h .
$$
Thus the private off product equals the ordinary predictor
to $o_{\mathbb P}(n^{3/2})$ after summing.
We have reduced the sum of actual off **marginal products** to
$$
           T_{23}(B)+\sum_e\partial_e T_{23}(B)\Delta_e
                          +o_{\mathbb P}(n^{3/2}).
$$
The first term vanishes by e689cfde (2). The second is bounded by
$(P\sqrt n/h)(Pn)=o(n^{3/2})$, using its stronger $K_{2,3}$
gradient, not any new evaluation of self-return.

## 2. Connected corrections: two active roots and arbitrary passive rims

The product-versus-joint discrepancy in a positive set $S$
admits the exact finite-depth telescope
$$
  \mathbb E\prod_{i\in S}F_i-\prod_{i\in S}\mathbb E F_i
  =\sum_j\left(\prod_{i<j}\mathbb E F_i\right)
                    \operatorname{Cov}\left(F_j,\prod_{i>j}F_i\right).
                                                               \tag{3}
$$
Here the order on the finite $S$ is fixed; preceding product
factors use independent actual arrays conditional on this $H$.
The raw-coordinate covariance telescope, followed by a finite
product rule inside its second Boolean brace, selects exactly
one other active root $\ell>j$. All other factors are ordinary
positive tests, on their prescribed independent arrays or
hybrid version as in d36ef907 §§1–3. The passive tests are counted
in the swept support but do not introduce extra marked pivots.

On a genuinely clean term, its two active roots meet
at the same pivot type. With one exterior extra their two
colors can meet only across **one** exceptional factor as
established above, hence they are incident rim edges.
There is no planted triangle of seed resources, so there
is no three-color tetrahedral alternative and no one-color
core can provide a pivot in two colors. The two active
ancestries own the whole simple link path between their
resources (or the common attached branch specified by the
pivot occurrence). A non-endpoint reserved initial label
cannot occur in this two-color path: neither ordinary seed
color can give birth to it, and the exceptional factor
between these two colors uses only their shared anchor and
one endpoint in each. An extra from a new label to an
initial endpoint outside both colors would not connect
them. In particular the length-one path is the suppressed
tag on the active endpoints and length two is allowed when
its anchor link path is exterior; if its closing edge is
present it is a further initial chord in this bipartite
rim template and already costs the second extra.

Apply the same comparison in both directions as
cfbe6b35 + 397ef0f1 + 13f6eb08 and d36ef907: for the
effective term preplant the entire one-extra simple path
and use the passive disjoint occurrence trees. On the common
clean sweep each raw pair of real type clocks maps to its
unique effective active position in the type order;
passive $X/Y$ slots or independent copies match as assigned
by (3). Extra-read conflicts reveal an additional geometrical
edge and are paid by a marked stopped skeleton, not by
multiplying a first-mismatch probability by the number of
candidate paths. More explicitly, retain the two active
causal routes and the ancestors of the bounded marked extra
endpoints, including any witnessed in a passive query.
The first/last cutoff and ordinary chain-integral arguments
are the same as 13f6eb08: a shared physical clock is charged
once, and full $Q^2$ survival controls are used only for
shallow completed side assays. The finite number of passive
roots changes only the bounded skeleton count. The moment
braces still force the **entire** selected path support
as in the reviewed path lemma; if stop occurs earlier,
the full core plus the diagnostic edge and its witness are
included in one annealed spread template. Only remaining
noncore abstract occurrences are filled by codegree after
the stop. Thus this adaptation gives exactly the
$p^{k+2}h^C$ marked error in (2), for each positive set.
It does not introduce any additional clock-conditioning,
and uses no assumed time-independent positive survival
property for the true continuation.

In the effective clean term the passive factors are
independent of the active joined path, and each contributes
its private occurrence probability, even if its raw
array had been shared on the genuine side. There is only
one term for this active pair in (3); there is no summation
over arbitrary first-contact or pivotal positions left after
the matched covariance. All side profiles may be replaced
by ordinary $m$: deleting the five-label internal set and
the own path factors changes each profile by relative $P/h$
since at most a bounded number of such types meet each
resource. Use the exact two-root path formula and replace
profiles in the already connected terms; on logarithmically
truncated lengths this costs $P/h$ times their positive
envelope, not $P/h$ times an uncancelled two-root moment.
The absolute control of all other four rim factors when
summed over their two completion labels is $O(1)$: use
$\sum_z|B_{uz}B_{vz}|=O(1)$ from e689cfde (1), for each
remaining full pair. Thus the aggregate replacement error
is $P/h$ times the full unsigned pair-path budget
$Pnd$, or $O(Pn^{3/2}/\sqrt h)$.
The discarded length tail is arbitrarily small by the
positive path formula and time factorials. After summing
the sign expansion in $S$, the only remaining connected
terms are the single effective adjacent-pair covariance,
times the **four** unchanged private signs at the other
rims of each $K_{2,3}$.

## 3. The two signed control weights

For a fixed anchor of a tested effective link path use the
7d88f29b ordered bounds: include the two endpoint survivals
of order $h^{-1}$; the signed sum over link paths grouped
by their distinct endpoints has $\ell^1$ sum at most
$P N_v/\sqrt h$ in that anchor link of size $N_v$.
The full positive sum, after deleting disjoint terms of
each pair covariance, is at most $P N_v$.
Summing over anchors these are $P n^{3/2}$ and $Pnd$
respectively, since $\sum_v N_v=O(nd)$. The signed
endpoint-grouped statement precedes any use of remaining
signed controls; it follows directly from §3 of that note.

**Two rims at one tip.** Let the common tip be $x$ and
the two anchors of the eventual $K_{2,3}$ be $u,v$.
For an active path $P$ anchored at $x$, the control
after summing legal completions has the form
$$
        e_2((B_{uz}B_{vz})_{z\ {\rm not\ in\ path\ or\ fixed\ labels}}).
$$
The off-diagonal signed Gram is $O(P/\sqrt h)$, the sum
of squared entries is $O(1/h)$, and excluding the
logarithmically many path labels costs $P/h$ in the first.
Thus this control itself has magnitude $P/h$; the
unsigned pair-path budget $Pnd$ suffices, giving
$O(Pn^{3/2}/\sqrt h)$.

**Two tips at one anchor.** The active rims are $ux,uy$;
$v$ is the other anchor and $z$ the third tip.
The control is
$$
        \sum_{\substack{v,z\ {\rm distinct,\ legal}\\v,z\notin P}}
                       B_{vx}B_{vy}B_{uz}B_{vz}.
$$
First remove the two path-label exclusions, keeping the fixed
labels and distinctness constraints. The result depends on
$u,x,y$ but not $P$, and its magnitude is at most
$P/\sqrt h$: the inner $z$ sum is
$(B^2)_{uv}$ minus at most two specified terms
(the two tested tips; diagonal contributions vanish), and
$\sum_v |B_{vx}B_{vy}|=O(1)$.
Reinstating the two path-label exclusions costs at most $P/h$
in absolute value by a union bound. If $v$ is excluded,
$B_{vx}B_{vy}$ is $O(1/h)$ and the unsigned inner Gram
is $O(1)$; if $z$ is excluded exchange the two summations
and again use that ordinary absolute Gram bounds the
remaining weight. Pay this exclusion error against
$Pnd$, not against the signed endpoint grouping.
For the path-independent main control use the signed
$P n^{3/2}$ endpoint budget. Both contributions are
$O(Pn^{3/2}/\sqrt h)$. Orientations and unordered tips/
anchors make only fixed multiplicity factors in these
vanishing bounds.

This finishes the true off conditional-mean estimate.
From e689cfde the true future noise and actual-density
recentering are $o_{\mathbb P}(n^{3/2})$.
The internal restoration from c399bd4f is
$(-6/5+o_{\mathbb P}(1))N_{2,3}p_*^7$, and
$\widehat q/p_*\to1$. These yield (1).
It would be unjustified to infer a second static
obstruction from (1) without computing the third signed
arm moment **after** whichever second-arm / C4 fit is used.

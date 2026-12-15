# One more group, or every future group?

**QRS design note for review, not a release theorem.** The classification
here has not been checked in Lean. The actual SAT response and its
reverse have been checked in [Record](../../../../lean/lean-4.34.1/Response/SATModel/Record.lean),
and the SAT nonexpansion in [Gram](../../../../lean/lean-4.34.1/Response/SATModel/Gram.lean).

## 1. Start with the experiment, not a pairing

Consider a deterministic test on finite **unordered bags** of letters.
The empty bag $e$ passes. Deleting letters from a passing bag preserves
passing. Remove letters that fail even as singletons. Write $L$ for the
passing bags and $uv$ for bag sum. A record $x$ is a finite nonnegative
mass on $L$. Failed mass has already been discarded. One may form $x$
by pushing a joint input through the test. Treating a single random
source as independent copies is not permitted.

For the question "which one fresh group kills this record?", the
sufficient data about a passing $u$ are just the forbidden fresh groups
$$
                    D_1(u)=\{a:ua\notin L\}.
$$
For a fresh distribution $v$ independent of the old answers conditional
on their reports, the new mass is
$$
    \sum_{u,a} x_u v_a \mathbf1_{a\notin D_1(u)}
       = Z\left(1-\sum_D R_D v(D)\right),\qquad
    Z=\sum_u x_u,\quad Z R_D=\sum_{D_1(u)=D} x_u.                 \tag{1}
$$
At zero mass use zero output. Thus the factorization used in the
insertion argument is the same test at **two cuts**. Which sets $D$
can occur determines which short edge expression is justified. In SAT
an atom for the bag is the effect of a whole warning group, not one of
the two independent sites exposed inside that group.

For comparison of *all* continuations replace a singleton by an arbitrary
bag. Take a multiplicative involution $*$ on bags preserving $L$ (including
the identity). Equivalently, permute the letters by an involution
preserving the test. Compare the two open ends in the same orientation by
setting
$$
 B(u,v)=\mathbf1_{uv^*\in L},\quad F=1-B,\quad D(u)=\{v:F(u,v)=1\}.
$$
$B$ is symmetric. Extend $B$ bilinearly to records. Let $M_z x$ append
the independent record $z$ to $x$ and discard failures, and let $z^*$
be its reorientation. Then
$$
                         B(M_z x,y)=B(x,M_{z^*} y).               \tag{2}
$$
Both sides sum the same passing triples $uav^*$, weighted by
$x_u z_a y_v$. Discarding an intermediate failure costs nothing precisely
because passing is hereditary. This is not a claim of independence of
the two sides of a single physical observation. It is an identity in
the raw response tables. A common unexposed mark, if present, must first
be fixed and the same mark used in both evaluations.

## 2. One fair extra letter tests the whole comparison

For $\sum_i c_i=0$ put $E(x,c)=-\sum_{ij}c_i c_j\log B(x_i,x_j)$.
Only lists with all pair masses positive, diagonal included, are tested.
Scaling any record by a positive constant makes no difference.

**Theorem.** Consider all finite lists of mixtures of passing bags.
The comparison $E(M_z x,c)\le E(x,c)$ for every common insertion
$z$ with positive endpoint pair masses holds **if and only if** it
passes this one test:

* Take **one letter** $u_1=b$ and **one passing bag** $u_2=w$
  that reject each other after alignment: $bw^*\notin L$. For any
  letter $a$, test $x_i=[e]+[u_i]$, $z=[e]+[a]$, $c=(1,-1)$.

Thus each input and insertion can be a fair coin. Exactly three
grammars pass, ignoring individually impossible letters:

* all bags pass;
* one nonempty $*$-invariant set of letters counts as votes, at most
  **one vote** is allowed, counting multiplicity;
* two disjoint nonempty vote types are exchanged by $*$, and votes
  of **both types together** are forbidden, with no limit on repetition
  of one type.

Other letters have no effect. These are also exactly the cases in
which $E$ is nonnegative throughout its domain.

**Proof of the local test.** The general comparison implies the test.
For the converse, keep $a$ fixed. Write $B_{ij}=B(u_i,u_j)$,
$F_{ij}=1-B_{ij}$, $h=B(z,z)$, $p_i=B([u_i]z,z)$ and
$q_{ij}=B([u_i]z,[u_j]z)$, with products discarding failures. By
deletion $q_{ij}\le\min(p_i,p_j)\le h$, and $F_{ij}=1$ forces
$q_{ij}=0$. The ratios before the logarithm are
$$
 d_{ij}=\frac{B(M_z x_i,M_z x_j)}{B(x_i,x_j)}
       =\frac{h+p_i+p_j+q_{ij}}{3+B_{ij}},\qquad s_i=\frac{h+2p_i}{3}.
$$
Always $d_{ii}\le s_i$: for $B_{ii}=0$ this is equality; otherwise
use $(h+3p_i)/4\le s_i$. If $F_{ij}=1$, then $d_{ij}=(s_i+s_j)/2$.
The test for this rejecting pair is simply
$$
 0\le E(x,c)-E(M_z x,c)=\log(d_{11}d_{22}/d_{12}^2).
$$
The arithmetic-geometric mean inequality forces equality:
$d_{11}=d_{22}=d_{12}=s_1=s_2$. In particular $p_b(a)=p_w(a)$
for all $a$, using the bag and letter as arguments. Also
$$
 p_w(a)=\sum_{r,s\in\{e,a\}}\mathbf1_{w r s^*\in L}=p_{w^*}(a)      \tag{*}
$$
by reorienting the whole bag and interchanging $r,s$.

**Classification.** Call a letter $b$ active if there exists a passing
$w$ with $bw^*\notin L$. The involution preserves activity; inactive
letters may be added freely. For an active $b$, test that pair with $a=b$. The term
$(e,b)$ in $(*)$ is lost relative to $h$ because $wb^*$ fails, so
$p_b(b)=p_w(b)<h$. The diagonal bound for the letter would be strict
if $bb^*$ passed. Therefore **every active letter rejects itself
after alignment**.

Let $w$ be any passing bag containing an active $b$. Since $bb^*$ fails,
$bw^*$ fails. The test gives $p_w(a)=p_b(a)$ for every $a$. By
deletion each summand in $(*)$ for $w$ is at most its counterpart for
$b$. Equality of the sums forces equality term by term, so
$$
                        wa\in L\quad\Longleftrightarrow\quad ba\in L.
$$
Two coexisting active letters consequently allow exactly the same
single-letter additions. In particular any minimal failing bag has
size two: each letter in a minimal failure is active, since the
remaining bag passes. Remove a last letter $a$, take any $b$ in the
remainder, and the pair $ba$ already fails.

All active letters have the same function $p_b(\cdot)$. For two of
them $b,c$ that coexist, compare each with the common bag $bc$. If
$bc$ fails, test $b,c^*$ and use $(*)$. If no active $b$ admits $bb$,
no two active letters can coexist (otherwise they share their
addition list and allow themselves), giving the one-vote rule. Otherwise
choose $b$ with $bb$ passing. Then $p_b(b)=2$ because $bb^*$ fails.
For every active $c$, exactly one of $cb,cb^*$ passes, since these
are the two single-addition terms in $p_c(b)=2$ and the double addition
contains $bb^*$. Hence $c$ has the addition list of $b$ or of $b^*$.
The two classes are exchanged, like types coexist, and opposite types
do not. The statement about minimal failures now gives the two-vote-type
rule. With no active letters every bag passes.

Conversely each of these rules has $F$ equal to disjoint all-one
blocks on the active classes of bags (classified by the type of their
votes; bags with no votes are neutral). Write $p_x$ for the vector of active
class proportions in a nonzero record. Then
$B(x,y)=|x||y|(1-p_x\cdot p_y)$, with $|x|$ denoting total mass.
Centering deletes the scale terms and the energy is
$$
              \sum_{j\ge1}\frac1j\left\|\sum_i c_i p_{x_i}^{\otimes j}
                                  \right\|^2\ge0.                 \tag{3}
$$
All logs used here are finite by the domain condition. This proves positivity.

## 3. Insertion deletes one coordinate

Here is the forward comparison in the three grammars. The separate
[reverse-insertion argument](WT-INSERTION.md) is **not** needed. In
particular no growth estimate or iteration on intermediate supports
is required.

Write $n(x)$ for the mass of neutral bags, $h=B(z,z)$, and write
$z_0=n(z)$ and $z_+,z_-$ for the respective masses in the two-type case.
For any previously passing pair, count the joint mass that still passes when
appending $z,z^*$. If the old pair is neutral on both sides, the
allowed new mass is $h$. If it already contains a vote, the allowed
new mass is a constant $\lambda$, independent of that vote's direction:

| Grammar | $\lambda$ | $h-\lambda$ |
|---|---|---|
| All free (convention) | $h$ | $0$ |
| At most one vote | $z_0^2$ | $2z_0(\lvert z\rvert-z_0)$ |
| Two opposed types | $(z_0+z_+)(z_0+z_-)$ | $\lambda-z_0^2$ |

In the last row an old $+$ permits a neutral or $+$ on the first
side and a neutral or $-$ **before** reorientation on the other side;
an old $-$ interchanges the factors. A failing old pair cannot be
repaired. Splitting on this one bit gives
$$
 B(M_zx,M_zy)=\lambda B(x,y)+(h-\lambda)n(x)n(y).                \tag{4}
$$
For a nonempty list, positive post-insertion pair masses imply
$h>0$ by deletion and hence $\lambda>0$ by the table.
For each record put $m'_i=|M_z x_i|$, let $p'_i$ be the vector of
active proportions **after** insertion, and set
$r_i=\sqrt{h-\lambda}\,n(x_i)/m'_i$. The same normalization gives
$$
 \begin{aligned}
 \lambda B(x_i,x_j)/(m'_i m'_j)&=1-p'_i\cdot p'_j-r_i r_j,\\
 B(M_z x_i,M_z x_j)/(m'_i m'_j)&=1-p'_i\cdot p'_j .
 \end{aligned}                                                    \tag{5}
$$
Thus it is the **comparison coordinates**, not the physical
probability vector, that lose the last coordinate. Positive diagonal
masses keep both vectors inside the unit ball. Apply (3) to these two
charts, since the one-record scale terms and the constant $\log\lambda$
cancel. Projection $(p'_i,r_i)\mapsto p'_i$ removes exactly the
tensor components that use the last coordinate. The energy drop is
the sum of their squared norms with weights $1/j$. This proves
nonexpansion.

For completeness, positivity alone also forces the same classification.
Dilute any passing bag with equal mass of the empty bag. After
normalizing by two the log cost is exactly $\log(4/3)F_{ij}$.
Adding the empty record as a zero-cost anchor balances arbitrary
coefficients. So every finite submatrix of $F$ is positive semidefinite.
A binary Gram matrix has identical rows at every off-diagonal one:
the two representing vectors are equal unit vectors. Thus a rejecting pair has identical
rejection lists and each rejects itself after alignment. Identical
lists give equal $p$ in $(*)$, since a failed $rs^*$ cannot be
repaired. The same classification in §2 follows.

## 4. Two checks on the interface

**3-SAT.** Each new group of two literals sends a vote of its sign if
both are hard hits, and otherwise a neutral letter. For one marked
direction, the prior opposite vote is the only rejecting state, and
only a double hit at the fresh group kills it. Equation (1) reads
$Z_{\rm new}=Z(1-Rp_1p_2)$. Keeping both directions gives the three
states from the last rule. With the sign reversal, the two
aligned forbidden classes are identical-sign votes. For side survival
probabilities $a,b$, the masses are
$(a(1-b),(1-a)b,ab)$. Between this record and the analogous one with
survivals $d,f$, the actual passing mass is
$$
                              af+bd-abdf .
$$
This is precisely `Field.join 1`; (2) is `Record.observed_reverse`; (4)–(5) give the
nonexpansion used by `Field.contraction`. Indeed, with inserted
survivals $u,v$ the table gives $z_0=uv$, $\lambda=uv$, so the
new compatibility is $uv(af+bd-uv\,abdf)$, the exact algebra in
`Field.cost_step`. Taking the identity instead of
the sign exchange would compare **opposite** nonempty classes and
would give different rejection lists to a rejecting pair. The choice of orientation matters.

**Colouring.** Each hit adds a colour; at least one colour must be
missing. A single insertion kills only a star with exactly that one
colour missing. So (1) reads $Z_{\rm new}=Z(1-R\cdot p)$, with a
wildcard for all larger missing sets. However, for all future groups
one has to remember the entire missing set: a continuation containing
all colours except $i$ tests whether $i$ is still missing. For $k\ge3$
there is a minimal failing bag of size $k$; all proper subbags pass.
None of the three rules permits that. Concretely on bags missing exactly
one colour, $B$ is an involutive permutation matrix for any colour
involution. Its number of positive eigenvalues is the number of cycles,
at least $\lceil k/2\rceil$. The whole-bag comparison fails, not the
one-group factorization or the separate entropy comparison on an edge.

### Concrete fair tests

These use one old letter and one old bag in the test of §2. With the mass convention above the three entries are
$(B_{11}^{\rm mix},B_{12}^{\rm mix},B_{22}^{\rm mix})$, evaluated
on the mixed records before and after insertion:

| Test | $u_1,u_2$ | $a$ | Before | After | Comparison |
|---|---|---|---|---|---|
| SAT, $*$ exchanges signs | $+,++$ | $+$ | $(3,3,3)$ | $(7,7,7)$ | equality |
| Three colours, $*$ identity | blue, red-green | blue | $(4,3,4)$ | $(16,9,7)$ | $4(7/4)<3^2$ |

The SAT pair $+,-$ passes after alignment, so it need not be tested;
for reference its entries with $a=+$ are $(3,4,3)$ and $(7,9,7)$.
One successful test is not the proof for SAT; the grammar is. The one
failed test for colouring suffices to disprove the universal comparison.
In particular this is not a statement about a prescribed orbit of
unmixed iid records.

The implication for exposition is narrow. Start with the requested
continuation, and keep the mass needed by that continuation. Marking a
fresh group and paying its likelihood is not a use of (4). Only the
additional comparison of two whole open stars needs the larger interface.
No assertion here transfers a tree calculation to a finite random graph
or supplies the strict contraction needed to select a SAT prior.

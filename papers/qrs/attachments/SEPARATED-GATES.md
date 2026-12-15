# When one selection preserves a whole gate's reports

**Working rule.** Selection may inspect only inputs that do not affect
the normalized answer. Test this on the full table, not separately on
each of its pure one-slot slices. This is the multiple-input extension of
the [one-slot test](../qrs.pdf#page=4).
It concerns the distribution of completions, not preservation of the
whole selected record.

## Start here: input and output contract

1. **Check the model.** Fix any observed gate label first. Each input
   slot has a finite record and a probability vector on its hidden
   letters given that record. The slot experiments are independent.
   Pay **once** by the total surviving mass, then sample all answers
   independently from the **same selected record's** normalized output.
   Check the joint law before selection: shared randomness, a new
   selection per sample, or sampling a fresh record per answer changes
   the question.
2. **Supply the raw table.** List every input tuple (including rejects)
   and its vector of nonnegative output masses **before normalization**.
   Use exact rational entries for [the Python helper](separated_gate.py).
   The table must be nonzero. No prior is needed to run the test.
3. **Apply the result.** On a pass, keep the fee as a separate scalar
   and update ordered answer moments by the formula below. On failure,
   save the returned conflicting rows, output letter and marking witnesses.
   At **any one fixed full-support prior per slot**, no finite input order
   suffices in general, even for two-answer agreement. This negative result
   ranges over *all* finite independent experiments at those priors. If
   some prior letters have probability zero, remove them before testing.
   For a specific smaller family of reports, a failure is a warning, not
   a proof of impossibility.

From this directory, with slot letters numbered from zero:

```python
from separated_gate import gate
# 00, 01 are rejected. 10 returns 0 and 11 returns 1.
K = {(0,0): (0,0), (0,1): (0,0), (1,0): (1,0), (1,1): (0,1)}
result = gate([2, 2], K)
assert result["pass"] and set(result["marks"]) == {0}
assert result["F"] == {(0,): (1,0), (1,): (0,1)}
```

The helper compares each fee with the same tuple at letter zero in
one slot; unequal fees mark that slot. Zero rows count here. Group
rows by their letters on the unmarked slots, in original order. Within
each group compare positive rows to one positive representative by
cross multiplication. On failure `conflict = (x, y, b)` means the
two rows disagree on normalized output letter `b`. On a pass `s`
lists all fees, and `F` gives the normalized response by unmarked
tuple. For the example, the answer law is exactly that of slot 1;
screening on slot 0 does not change it. For instance, if the two
priors are fair and slot 1 reveals its bit perfectly, the mean fee
is $1/2$ and the probability of the answer word 11 is $1/2$, **not**
$1/4$. The two answers use the same revealed bit.

**What to compute next.** For a pass, let $I$ be the unmarked inputs.
Given slot posterior vectors $P_i$, retain their ordered moments
$M_i(a^1_i,\ldots,a^r_i)=E\prod_{\ell=1}^r P_i(a^\ell_i)$.
Whenever the mean fee is positive, the selected word probability is
$$
  \Pr(b_1,\ldots,b_r)=
  \sum_{a^1_I,\ldots,a^r_I}
     \prod_{\ell=1}^r F(a^\ell_I,b_\ell)
     \prod_{i\in I} M_i(a_i^1,\ldots,a_i^r).
$$
The mean fee is the original fee table averaged over the product
prior. Keep it if gate labels will later be compared. The formula
does not recover the law of the selected inputs.

**Lean shortcut.** Import [`Response.QRS.SeparatedRows`](../../../lean/lean-4.34.1/Response/QRS/SeparatedRows.lean);
open `Response.QRS.Separated`. Prove `hr : Rows K` and `hl : Live K`.
Use `all_words (hr.factors hl) hs ht hmatch horder w` with the two
positive mean fees, input moment equalities and requested word order.
For rejection, `conflict hq x y he b hne k` takes a full-support prior,
agreement of the two rows off marked slots, and the unequal cross
products. See `paidBit_rows` and `equalBits_fails` for worked proofs.
The Python helper is not a Lean proof generator.

## 1. The smallest warning: agree or reject

Two independent report channels describe fair bits. Keep only equal
bits and return their common value. With posterior probabilities $x,y$
of one, the two output masses are $(1-x)(1-y),xy$. Fixing either
hidden bit to a pure input makes the normalized answer constant on
survival. Freezing a report at its mean $1/2$ makes survival constant
instead. Both checks miss the problem.

Take $y$ equally likely to be $1/4$ or $3/4$. Use either left report

* $x=0,1/2,1$ with probabilities $1/8,3/4,1/8$, or
* $x=1/4,3/4$ with probabilities $1/2,1/2$.

The left moments through order three agree: $1/2,5/16,7/32$.
Both experiments retain mass $1/2$. But the probability of two ones
from the **same selected report** is
$$
 2\,E\frac{x^2y^2}{(1-x)(1-y)+xy}
 =\frac{23}{64}\quad\text{or}\quad\frac7{20}.
$$
The gap is $3/320$. Two nontrivial inputs and two output letters are
the minimum sizes for this failure of the pure-slice check.

## 2. A finite table test, at fixed priors

Take a nonzero nonnegative table $K(a,b)$ on finite alphabets with
$a=(a_1,\ldots,a_d)$. At each slot fix **one full-support prior** $q_j$.
The random posterior vectors $P_j$ are independent, finitely supported,
and $E P_j=q_j$. These are genuine experiments: at a report atom of
probability $w$ and posterior $p$, assign joint masses $wp_i$.
For a tuple $p$ of report values put
$$
 y_b(p)=\sum_a K(a,b)\prod_j p_j(a_j),\quad
 s(p)=\sum_b y_b(p),\quad W(p)=y(p)/s(p).
$$
Select the report tuple once with relative weight $s(P)$; on zero mass
the contribution is zero. The common normalizer is $s(q)>0$. A completion
is one independent draw from $W$ given the selected tuple.

**Theorem.** The following are equivalent.

1. For some finite $k\ge2$, the slotwise moments through $k$ determine
   just the **probability of agreement of two completions** for every
   choice of independent experiments at the specified priors. In fact it
   suffices to compare two experiments differing in only one slot,
   using at most $2k+6$ common candidate records there and two records
   in every other slot, all posteriors interior.
2. Mark an input slot if changing only its letter can change the total
   row mass $s(a)=\sum_b K(a,b)$. Let $J$ be the marked slots and $I$
   their complement. Among positive rows with the same $a_I$, the
   normalized output rows are identical. Equivalently there is a
   stochastic table $F$ with
   $$
          K(a,b)=s(a_J)F(a_I,b).
   $$
3. For **every** order $r\ge1$ and every choice of priors with positive
   total fee, the slotwise moments through $r$ determine the complete
   joint law of $r$ completions.

Thus the test uses only entries of $K$. Compare normalized rows by cross
multiplication. Marking a slot only requires finding one pair of
different fees. No posterior family needs to be enumerated.

**Why sufficiency is exact.** The fee depends only on $J$, even when
the fees within $J$ are not products. Integrating the fee over these
records gives precisely the common normalizer. Independence leaves
the entire joint law of the $I$ records unchanged. The answer is the
multilinear map $F$ applied to those records, so each word probability
is a polynomial of degree at most $r$ in each slot separately. This
proves 2 ⇒ 3; summing the diagonal gives 3 ⇒ 1.

**Why a fixed prior still detects an offending slice.** Fix one slot
and hold the others at an arbitrary tuple $v$ of interior reports.
Suppose both the fee and the normalized output vary in that slot.
Through its prior take a short interior line $p(t)=q_j+td$ such that
the fee slope is nonzero and the normalized answer varies. Such $d$
exists: the first failure is a proper linear kernel and the second is
also a proper linear kernel, by differentiating the normalized affine
map at $q_j$. For a normalized affine map with scalar affine denominator,
a zero derivative in a direction implies constancy along that line.

**No background cancellation.** Use $m=2(k+2)$ to keep the arithmetic
uniform. On $p_\ell=q_j+\ell h d$ for $\ell=0,\ldots,m$ with $h>0$
small, split $(-1)^\ell\binom{m}{\ell}$ into positive and negative
parts. Each has mass $2^{m-1}$. Their normalized moments agree through
order $m-1$ because the $m$-th difference kills lower degrees.
In each experiment give its stencil law half the probability and put
the remaining half at one common compensating point $q_j-(m/2)hd$.
Both now have prior $q_j$ and use a common list of $m+2$ possible points.
In every other slot independently place probability $t/(1+t)$ on the
prescribed $v_i$ and the rest on $q_i+t(q_i-v_i)$, taking $t>0$ small.
All reports are interior. Consequently every background gives positive
fee on the line: any single positive entry of $K$ contributes positively.

Fix any background and any one output letter. Write its mass as $c+d'\ell$
and the fee as $a+b\ell$. The signed gap before normalization is
$$
 \sum_{\ell=0}^m(-1)^\ell\binom m\ell
 \frac{(c+d'\ell)^2}{a+b\ell}
 =\frac{(ad'-bc)^2 b^{m-2} m!}{\prod_{\ell=0}^m(a+b\ell)}.
$$
For $b=0$ both sides vanish. Otherwise multiply the fraction by $b^2$:
it becomes an affine function plus $(ad'-bc)^2/(a+b\ell)$.
The $m$-th difference of the reciprocal is
$(-b)^m m!/\prod_{\ell=0}^m(a+b\ell)$, by induction. Since $m$ is even,
no letter or background contributes a negative gap. The chosen background
has positive probability and a strictly positive gap on some letter.
Averaging and dividing by the common positive normalizer therefore still
separates the two agreement probabilities.

**From slices to disjoint inputs.** Suppose slot $j$ is marked.
Join a witnessing pure tuple $p_0$ to any target $p_1$ by the arc
$(1-t)^2p_0+2t(1-t)q+t^2p_1$, which is interior for $0<t<1$.
At each $t$ freeze the other slots. Let $D(t)$ be the fee difference
for the witnessing letters in $j$, and $E(t)$ the cross product
$y_b(p)s(p')-y_b(p')s(p)$ for any two test inputs of slot $j$.
Either every fee is equal or the output posterior is constant, hence
$D(t)E(t)=0$. Both are polynomials, and $D(0)\ne0$. Thus $E$ vanishes
identically, including at the target.

Inside the simplex we can now fix each marked slot in turn without
changing any normalized answer. For two pure tuples agreeing off the
marked slots use arcs toward the same interior $q$; cross multiplication
extends the agreement to their endpoints. To define $F$, fix the marked
coordinates to those of any one positive row. Its fee stays positive
as all other letters vary, by the definition of marking. Normalize these
rows. The cross products give $K=sF$ everywhere, **including zero rows**.

**Lean entry.** [SeparatedEquivalence](../../../lean/lean-4.34.1/Response/QRS/SeparatedEquivalence.lean)
uses the original table and dependent slot alphabets. Inside
`Response.QRS.Separated`, `factors_iff` is exactly the restricted
two-copy trial iff; `all_words` obtains every ordered word on the
original coordinates. Its proof exchanges one group of coordinates
between two independent samples, first at the hidden letters and
then at the records. This proves the cancellation without constructing
a smaller alphabet. [SeparatedCriterion](../../../lean/lean-4.34.1/Response/QRS/SeparatedCriterion.lean)
contains `failure` (an offending slot for every finite order) and
`row_match` (cross multiplication). The grouped variant
[`table_closes`](../../../lean/lean-4.34.1/Response/QRS/SeparatedGates.lean) also allows
dependence *within* the fee-only group.

## 3. What this says, and does not say, about a four-copy law

At a fixed observed gate with independent incoming reports this test
allows us to drop the fee-only inputs **for the normalized answer**.
On a finite independent tree the rule iterates: retain the scalar
subtree masses to compute fees, and propagate completion moments on
the remaining inputs. With deterministic retained responses, the
surviving gate is an ordinary deterministic gate without rejection.
If the gate labels themselves are selected, their law must still be
reweighted by their total fees. Independence and stationary priors for
the resulting observed tree must be checked, not presumed.

This is an exact **update** criterion, not a claim that four answers
identify every higher-order law. Even with no selection at all, the
[ten-letter example](https://github.com/ChanTinPing/sun-prize-research/blob/ed52fbf91c1ebf2d0c723862cf35e2aaf35e82b2/research/qrs-unification/SIX-CYCLE.md)
matches five answers at every depth but has distinct leading six-answer
coefficients. To use the two-label four-copy identification theorem,
check the [critical propagation and minimum-image conditions](https://github.com/ChanTinPing/sun-prize-research/blob/1b1aad0c9b09fd09145383b74f60e31d0f95cd67/research/qrs-unification/MINIMUM-RANK.md)
on the retained tree. Conversely, failure of separation excludes
universal finite-order updating from ordinary moments; it does **not**
exclude a special invariant family of reports, controlled approximation,
or a different selection rule.

Independence is essential. If selection keeps a second fair bit equal
to one and the answer is the first bit, the table separates. Revealing
both bits, and taking them identical instead of independent, changes
the selected answer from a fair bit to a deterministic one.

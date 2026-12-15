# Counting internal support by endpoint weights

This gives an alternative proof of the summation after (7) in [Warning I §5](WARNING-REDUCTION.md). Parallel edges carry their actual slot indices. We never need to count their possible orderings.

## Two endpoint marks

Let $E$ be any finite set of proposals, each with two named endpoints in $S$. Loops are allowed and count twice. Suppose a family $\mathcal A$ consists of subsets of $E$ in which each vertex has degree at least two. For $w>0$ and $x_v\ge w\deg_E(v)/2$,
$$
 \sum_{F\in\mathcal A} w^{|F|}\le\prod_{v\in S} e^{1+x_v}x_v .
$$
If a vertex has $x_v=0$, the family is empty. Otherwise put $y_v=1+1/x_v$. Give proposal $ij$ the factor $\sqrt{y_i y_j}$. On each admissible subset the product of factors is at least $\prod_v y_v$. Hence
$$
 (\prod_v y_v)\sum_{F\in\mathcal A} w^{|F|}
 \le \prod_{ij\in E}(1+w\sqrt{y_i y_j})
 \le \exp\Big(\sum_v w\deg_E(v)y_v/2\Big)
 \le \prod_v e^{1+x_v}.
$$
Use $1/y_v\le x_v$. See [two_marks](../../../lean/lean-4.34.1/Response/Regular/TwoMarks.lean).

## Applying the estimate

Fix $s$ sites $S$, hard colours $a_v$ and alternative witnesses $b_v$. Select every incoming slot carrying $b_v$ at $v$. A proposal has two actual slots, one at $v$ and one at $u$ with $a_u=b_v$. It is either

* single, when only the first slot is selected, with both marks placed at $v$, or
* double, when both are selected, requiring $a_v=b_u$, with marks at $v,u$.

Each actual pair is recorded once. Both orientations of doubles are allowed in the candidate set. The number of marks at $v$ is at least two since the unique selected slot at a site with exactly one selection cannot send a hard colour. With $s_i=|\{v:a_v=i\}|$, the full candidate degree at $v$ is at most $4d^2 s_{b_v}$, two marks for every possible single and one for each orientation of every possible double. Even incompatible subsets are allowed when enlarging the sum.

For a valid specification, (7) and the cost of prescribed matches give an upper bound $B^s w^{|F|}$ up to the common planting factor. Indeed each match prescribes both input labels. A single's opposite input is determined by whether there is another selection at the first site. One may take $B=O(k^{-3})$ and $w=O(1/(nk\log k))$. Choose a constant $A>0$ with
$$
 B k^3\le A,\qquad 2wd^2n\le Ak\log k.
$$
For $s_i\le6\delta n/k$ with $6A\delta\le1/2$, take $x_v=2wd^2s_{b_v}\le M=(\log k)/2$. Summing over all witness colours gives at most $(e^{1+M}2wd^2s)^s$ before the factor $B^s$. Summing over all first colours and all supports at size $s$ gives at most
$$
 \big(B k e^{1+M}2wd^2 e n\big)^s \le 2^{-s}
$$
when $\log k\ge32 e^2 A^2$. The last step uses $(\log k)/4\le k^{1/4}$. Thus the sum for $s\ge r$ is at most $2^{1-r}$ before the common planting factor.

[SupportTail](../../../lean/lean-4.34.1/Response/Regular/SupportTail.lean) checks this finite summation, including the colour cap and explicit large-$k$ test. 
## Event bound on the warning network

[changes_certificate](../../../lean/lean-4.34.1/Response/Regular/ChangesCertificate.lean) applies to any valid warning on a network with a naming of the $d$ sockets at each vertex. Each failure of the internal support restriction in [Pruned](PRUNED.md) gives the support set and both colour maps. For the recorded subset, keep all single proposals whose selected slot is first. For a double keep only the orientation of increasing hard colour. These colours differ by validity. [SupportData.covers](../../../lean/lean-4.34.1/Response/Regular/SupportCover.lean) proves the two-mark property for this record.

For a finite ensemble of such networks with nonnegative masses, suppose that for each fixed $S,a,b,F$ the total mass having the stated hard and witness colours on $S$, satisfying internal support there for those witnesses and yielding that exact record is at most $J B^{|S|} w^{|F|}$. Then [large_changes](../../../lean/lean-4.34.1/Response/Regular/LargeChanges.lean) bounds the mass violating the restriction with cutoff $r$ by $2J\,2^{-r}$. This charges a violation to every applicable certificate, so no uniqueness of witness choices is required.

The per-record estimate remains to be derived for the actual planting measure in Lean. The union bound does not assume the probability of the violation event or the first-moment lower bound.

## The input labels

The exact value of a nonselected opposite input need not be determined. Place all slots named in the record in sets $D_v$. At such a slot permit a wildcard or the opposite hard colour (known from the record and first colours). At all other slots exclude $a_v$ and $b_v$. The latter exclusions follow from the hard centre and recording all selections. The former condition follows because any hard message comes from a hard centre of the same colour.

[PrescribedTape](../../../lean/lean-4.34.1/Response/Regular/PrescribedTape.lean) proves that for any fixed such menus on $S$, under the independent star law their probability is at most
$$
 B^{|S|} R^{\sum_v |D_v|},\qquad
 B\ge (1-2p)^d/Z_d,\qquad
 (1-2p)R\ge 1-kp+p.
$$
Indeed the menu masses are precisely $1-2p$ and $1-kp+p$ before conditioning on validity. The proof uses only $p,1-kp,1-2p,R\ge0$ and $Z_d>0$. For disjoint matching specifications the power of $R$ is twice the number of prescribed pairs. This is the input-law part of (7). It remains to connect these menus and the conditional matching probability to the record event.
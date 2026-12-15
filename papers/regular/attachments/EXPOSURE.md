# Exposing prescribed matches under the planted law

[expansion_bound](../../../lean/lean-4.34.1/Response/Regular/ExpansionBound.lean) completes the finite reduction of [internal support](SUPPORT.md) to three properties of typical tapes. It works for arbitrary nonnegative masses on a finite set of valid warning outcomes. The socket naming, pairing and warning may all depend on the outcome.

A tape $x$ gives the incoming letter at every named socket $(v,i)$. Write $\mu_x$ for the original mass restricted to the fibre of $x$, without renormalizing. In each fibre assign a class $c(s)$ to each socket $s$, recording in order its incoming and outgoing letters. If the pairing is $\tau$, these letters are $x_s$ and $x_{\tau s}$. The class map must be common to the fibre. The three hypotheses [TypicalTapes](../../../lean/lean-4.34.1/Response/Regular/TypicalTapes.lean) are

1. $\|\mu_x\|\le J\prod_v \mathrm{starLaw}_p(x_v)$.
2. The pairing law under $\mu_x$ is invariant under conjugating by a transposition of any two sockets of the same class.
3. Every occurring class with distinct letters has size $M$ satisfying $QM\ge e$.

The first condition concerns only the tape. The second is the symmetry of uniform compatible matching. No bound for prescribed matches or large support sets is assumed.

## Matching cost

Fix disjoint socket pairs whose two inputs are distinct. Order the finite input alphabet and orient each pair with the smaller input at the source. For a realizable prescription all source classes are disjoint from all target classes because the two ordered letters increase at each source and decrease at each target. Expose pairs one by one. After $j$ targets in a class of size $M$ have been used, the next target in that class can be exchanged with each of the other unused sockets, leaving all previous assignments and all sources fixed. Thus the mass of the new constraints times $M-j$ is at most that of the old constraints. This uses disjoint possible targets for just one source at a time. See [remaining_bound](../../../lean/lean-4.34.1/Response/Regular/RemainingBound.lean).

After multiplying these estimates, $r$ targets in a class cost the reciprocal falling factorial. For $0<r\le M$,
$$
 (M)_r\ge(M/r)^r r!\ge(M/e)^r.
$$
The first inequality follows factor by factor, the second by taking the degree-$r$ term in the exponential series at $r$. Thus each prescribed pair costs at most $Q$, even at full exhaustion. The proof of [oriented_pairs](../../../lean/lean-4.34.1/Response/Regular/OrientedPairs.lean) requires neither independence across classes nor a sequential exposure algorithm.

## Record cost and conclusion

For a [record](SUPPORT.md) $F$ from an actual violation, all its endpoints are distinct. A reversal of a double is excluded by the hard-colour orientation in the record, and a single is selected at only one end. Every named match has distinct input letters since its first input is the alternative colour $b_v$, and its other input is either $a_v$ or a wildcard. The record orientation need not agree with the exposure orientation.

[fixed_record](../../../lean/lean-4.34.1/Response/Regular/FixedRecord.lean) combines the two estimates. For each tape satisfying the input menus first pay $Q^{|F|}$. The $2|F|$ constrained slots then cost $R^{2|F|}$ in the independent tape estimate, giving
$$
  J B^{|S|}(R^2Q)^{|F|}.
$$
Consequently the mass violating the internal support restriction with cutoff $r$ is at most $2J\,2^{-r}$, provided
$$
 (1-2p)^d\le B Z_d,\quad 1-kp+p\le (1-2p)R,\quad
 Bk^3\le A,\quad 2R^2Qd^2n\le Ak\log k,\quad
 6A\delta\le 1/2,\quad \log k\ge32e^2A^2.
$$
Here $A,R,Q,Z_d>0$, $p,1-2p,1-kp,J\ge0$ and $n,k\ge1$. The star and matching scales from Warning I allow bounded $A$ since $B=O(k^{-3})$, $R=O(k^{-1})$, $Q=O(k/(n\log k))$. The link from the actual planted count to the three fibre properties with $J=e^{o(n)}$ and the joint asymptotic choice of constants still require verification.
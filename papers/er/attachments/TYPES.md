# Counting by replacing one label

[ER II, §3](ER-LOCAL.md) counts a prescribed vertex and port profile using factorials. Here is a finite alternative. It uses the same [permutation identity](../../../lean/lean-4.34.1/Response/Regular/Pairings.lean) as the regular paper. The alphabet may depend on the size of the problem. All losses are explicit.

## 1. A one-coordinate comparison

Let $p$ be a probability vector on a finite alphabet $A$. For $N$ independent draws, write $M(h)$ for the probability of histogram $h$. If $g=h-e_x+e_y$, with $x\ne y$ and $h_x>0$, then
$$
 M(h)h_xp_y=M(g)g_yp_x .
$$
Mark a position of colour $x$ in a word of type $h$ and refresh that position to $y$. Reverse the move. The [pointed identity](../../../lean/lean-4.34.1/Response/ER/Histogram.lean) follows by summing over the marked coordinate. This proof divides by no colour probability.

If $t=Np$ is integral, then $t$ is a [mode](../../../lean/lean-4.34.1/Response/ER/Mode.lean). Indeed, any different maximizing histogram $h$ has $h_x>t_x$ and $h_y<t_y$ for some $x,y$. Moving one occurrence from $x$ to $y$ gives $g_y\le t_y$ and $h_x p_y>g_y p_x$, impossible at a positive maximum. There are at most $(N+1)^{|A|}$ histograms. Each word of type $t$ has probability $\exp(-NH(p))$, where $H(p)=-\sum_a p_a\log p_a$ with the continuous convention at zero. Thus the number $W_N(t)$ of such words satisfies
$$
 \frac{\exp(NH(p))}{(N+1)^{|A|}}\le W_N(t)\le \exp(NH(p)).
$$
See [ways_bounds](../../../lean/lean-4.34.1/Response/ER/Empirical.lean).

## 2. Pairing an involution

Take $N=2m$ sockets with labels of type $t=2mp$. Let $\tau$ reverse a label, $\tau^2=1$, and suppose $p$ is invariant under $\tau$. Permute the sockets uniformly and group consecutive slots into ordered pairs. Each label word of this type has the same probability. Let $P$ be the probability of compatibility in every pair. Then
$$
 P\,W_{2m}(t)=\#\{a\in A^m:\mathrm{hist}((a_i,\tau a_i)_{i=1}^m)=t\}.
$$
Indeed the first label in each compatible pair determines the second. This equality keeps the original matching measure, including repetitions and self-reversing types.

For every word $a$ on the right, its iid probability **squared** is $\exp(-2mH(p))$ by reversal invariance. Hence the right side is at most $\exp(mH(p))$. If $mp$ is integral, it is at least $W_m(mp)$. Apply the two bounds of §1:
$$
 (m+1)^{-|A|}\exp(-mH(p))\le P
 \le(2m+1)^{|A|}\exp(-mH(p)).
$$
The upper bound needs no parity assumption. For the lower bound the sufficient even profile is exactly the one used in the rational construction. The [Lean proof](../../../lean/lean-4.34.1/Response/ER/Paired.lean) does not assert that this is necessary.

## 3. A complete finite profile

There are $n$ labelled vertices and $m$ pairs. Write $R,D,A$ for the finite alphabets of vertex records, degrees and port labels. Each record prescribes its degree and a row of port counts. Fix the degree of each vertex. A representative array of records gives empirical laws $p,q,s$ on $R,D,A$ respectively, with $s$ invariant under reversal.

First use [a permutation of vertices](../../../lean/lean-4.34.1/Response/ER/Within.lean). Every degree list with empirical law $q$ has the same number of preimages among record arrays with empirical law $p$. Hence the number of arrays compatible with the prescribed degree list is exactly
$$
 W_n(np)/W_n(nq).
$$
For each compatible array the port histogram is $2ms$, by summing the prescribed rows. Thus the expected count $Z$ of compatible arrays under the uniform pairing is the displayed ratio times the probability in §2. With
$$
 L=n(H(p)-H(q))-mH(s)
$$
we obtain [the finite profile estimate](../../../lean/lean-4.34.1/Response/ER/Record.lean)
$$
 \frac{e^L}{(n+1)^{|R|}(m+1)^{|A|}}\le Z
 \le(n+1)^{|D|}(2m+1)^{|A|}e^L .
$$
As in §2, the left inequality assumes $ms$ is integral. For fixed alphabets and $m=O(n)$ this gives precisely the exponential rate of ER II (5). The counting lemma makes no assertion that a given profile approximates the desired limiting tree or survives the pruning.

## 4. Returning to independent vertex names

Let $w$ assign an owner to each of the $2m$ labelled sockets. Write $d_v$ for the number owned by vertex $v$ and $h$ for the list of degree labels, where each label denotes a distinct integer. If $M(d_1,\ldots,d_n)$ is the probability of these **ordered** counts under $2m$ uniform independent draws from the vertices, then for any $\lambda>0$
$$
 M(d_1,\ldots,d_n)\Pr(\mathrm{Po}(n\lambda)=2m)
 = \prod_v\Pr(\mathrm{Po}(\lambda)=d_v).
$$
One proof starts with all counts concentrated at one vertex. For one unit moved from a positive count to another vertex, the pointed identity in §1 and the Poisson recursion give identical ratios on the two sides. The [formal proof](../../../lean/lean-4.34.1/Response/ER/DegreeLaw.lean) multiplies through before recursing, so it also works at zero parameter. In particular $M$ is at least the displayed product.

Given these counts, the labels of the endpoints are distributed as $w$ composed with a uniform permutation of the sockets. A test invariant under vertex permutations has the same average on every relabelling of the degree sequence. There are $W_n(nq)$ such sequences. For a nonnegative test, keeping just these terms proves an unconditional lower bound equal to its uniform-pairing average times
$$
 W_n(nq)\prod_v\Pr(\mathrm{Po}(\lambda)=d_v).
$$
See [sample_lower](../../../lean/lean-4.34.1/Response/ER/Shuffle.lean). This accounts for the entropy of assigning degrees to vertex names. Keeping just one fixed assignment can incur a linear loss in the logarithm.


Writing $q$ for the empirical degree distribution, the cost is at least
$$
 \exp\{-nD(q\Vert\mathrm{Po}(\lambda))-|D|\log(n+1)\}
$$
by §1. The divergence uses the **unconditioned** Poisson masses even if the empirical support is bounded. See [affordable](../../../lean/lean-4.34.1/Response/ER/Price.lean).

In particular, take the test that some colouring violates at most $r$ pairs. If a count $Z$ on socket permutations is supported on this event, then its probability of being nonzero, times this cost factor, is a lower bound for the probability that deleting at most $r$ vertices suffices in the independent-endpoint model. Indeed, remove one endpoint per violation. Only the test needs to be invariant under vertex permutations. The count itself can use a fixed labelling of the sockets. See [forget](../../../lean/lean-4.34.1/Response/ER/Forget.lean).

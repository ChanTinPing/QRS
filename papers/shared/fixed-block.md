# Observed entropy with a fixed block of new vertices

This is an alternative to the growing blocks in [the observation bound](observation.md). It applies to the same finite typed model, including the bipartite specialization. A fixed block lets us use a second moment under the posterior in place of the chain rule for the information in a long list of attachments. The difficulty is that a bounded number of edits can still cost order $\log n$ in entropy. We will compare the two experiments against a function of the observation whose **first differences** have bounded size after division by $\log n$.

Fix rational type frequencies and a block size $B$ such that the added vertices and $b=LB/2$ are integral. Set $h=2b$. For target size $N$ freeze $H=2\lfloor N^{4/5}\rfloor$ and $T=\lfloor N^{1/5}\rfloor$ throughout the telescope. Use sizes $N^{9/10}\le n\le N$ in the residue class of $N$ modulo $B$. At the initial end the divergence is $O(N^{9/10}\log N)=o(N)$, even using the entire logarithm of the number of ordinary outcomes. At every step the number of holes is $o(n)$, and the concentration and deletion arguments of §§2–3 there are uniform. Here and below the constants may depend on the fixed alphabet, types and block size.

## 1. Binary pins suffice

Use $J$ uniform on $0,\ldots,T-1$. For each of $J$ independent trials choose a uniform hole and a uniform symbol. Reveal the two choices and the bit testing equality to that symbol. Under the reference law use a fair independent bit. The increase in divergence is between zero and $T\log 2$.

Condition on the observation so far. Let $f_i$ run over these bit tests with their sampling law, let $\langle\cdot\rangle$ denote posterior mean and write
$$
 C=E_{i,j}\operatorname{Cov}(f_i,f_j)^2.
$$
Revealing a bit raises the expected mean square of the predictions by at least $C$. Indeed the increase for $i$ on observing $j$ is the squared covariance divided by the variance of $j$, with zero increase at zero variance. Hence $EC\le1/T$ by telescoping. See [the finite calculation](../../lean/lean-4.34.1/Response/ER/PinBudget.lean).

Here is a useful consequence for any test $0\le g\le1$ of the entire hidden state. Draw two independent posterior replicas $w,w'$ and set
$$
 R(w,w')=E_i (f_i(w)-\langle f_i\rangle)(f_i(w')-\langle f_i\rangle).
$$
Then $\langle R^2\rangle=C$ and
$$
 E_i\operatorname{Cov}(f_i,g)^2
   = \langle g(w)g(w')R(w,w')\rangle\le\sqrt C .
$$
In particular $E_i|\operatorname{Cov}(f_i,g)|\le C^{1/4}$. The bound is uniform in $g$ chosen before drawing $i$. Factor a product of a fixed number of tests by taking $g$ to be the product on all remaining positions. Induction and summation over the fixed symbol alphabet show that the averaged total variation error of the joint posterior from the product of its marginals is $O(T^{-1/4})$. The test indices are sampled independently. Sampling distinct holes instead changes the estimate by $O(1/H)$.

All the attachments in either comparison now have **bounded total size**. Apply the tuple estimate to all of them at once, including the one additional random hole needed to follow a posterior after reattachment. In the density relative to a uniform ordered tuple, the falling factorial denominators may be replaced by the fixed inverse proportions with $o(1)$ uniform error on good supplies. The density there is bounded by a constant. On the complement the exponentially small probability absorbs even a power of $N$ from the bounded tuple length. The resulting density is a product of the corresponding $Z_t$ and $Z_e$ on independent positions. Its factors have mean $1+o(1)$ since the empirical posterior mean converges to $p$. For nonnegative factors, $\ell(\prod_i z_i)=\sum_i\ell(z_i)\prod_{j\ne i} z_j$ including at zero. This gives (3) of the observation bound summed over the entire block. Keeping one more random hole in the joint estimate shows by normalization that the expected change of its posterior is $o(1)$. Thus the deletion tests still use the same empirical channel. This avoids conditioning successively on an increasing list of reported positions.

The [replica bound](../../lean/lean-4.34.1/Response/Observation/Pin.lean) and [tuple estimate](../../lean/lean-4.34.1/Response/Observation/Tuple.lean) give a finite form. For a tuple of length $k$, let $L$ be the sum over prefix lengths below $T$ of the expected absolute difference between its joint success probability and the product of the individual probabilities. Then $4u^3L\le k(1+3Tu^4)$ for every $u\ge0$. Taking $u=T^{-1/4}$ gives $L/T\le kT^{-1/4}$.

## 2. Smoothing a bounded increment

Let $C_m$ now denote a multinomial count vector from $m$ independent draws of a law $p$ on a fixed finite set of **orbits** with strictly positive masses. Let $F$ have oscillation at most $D$ under one replacement on counts of total $m+h$. Write $G(v)=E F(C_m+v)$ for nonnegative integer vectors $v$ of total $h$. For any reference orbit $a_0$,
$$
 G(v)=G(h e_{a_0})+\sum_a v_a d_a+O_h(D/\sqrt m),
 \quad d_a=G((h-1)e_{a_0}+e_a)-G(h e_{a_0}).                 \tag{1}
$$
Indeed $|d_a|\le D$. For a bounded test $|g|\le D$,
$$
 E g(C_m+e_a)-E g(C_{m+1})
 = E\left[g(C_{m+1})\left(\frac{(C_{m+1})_a}{(m+1)p_a}-1\right)\right]
$$
by exchangeability at a single distinguished draw. [Distinguishing a draw](../../lean/lean-4.34.1/Response/Observation/Walk.lean) gives the identity for all finite alphabets. The [binomial variance bound](../../lean/lean-4.34.1/Response/Observation/Shift.lean) controls its absolute value by $D/\sqrt{(m+1)p_a}$. Apply the identity to the first difference of $F$ for one replacement, keeping the other $h-2$ entries fixed. Changing any one of the remaining entries changes that expected first difference by $O(D/\sqrt m)$. Telescoping at most $h$ replacements gives (1), including the immediate cases $h=0,1$.

Consequently the expectations for two bounded increments independent of $C_m$ differ by at most
$$
 D\|EV-EU\|_1+O_h(D/\sqrt m).                                \tag{2}
$$
The [first-difference expansion](../../lean/lean-4.34.1/Response/Observation/Affine.lean) and [perturbation theorem](../../lean/lean-4.34.1/Response/Observation/Increment.lean) give (2) with error at most $4h^2\max_a D/\sqrt{(m+1)p_a}$. Only their **mean vectors** need to match. Conditioning on the identities of the new vertices too early would lose this property.

## 3. Comparing entropies with a bounded first difference

Encode an observation at size $n+B$ by the incidence bits of all possible matching edges and all possible indexed pin records, including their answers. This is an injection into $\{0,1\}^I$ for $|I|$ polynomial in $N$. Permutations within types act by coordinate permutations. Write $d$ for Hamming distance, $P$ for the target law and use a cost $c$ per changed bit. Put
$$
 F(y)=-\log\sum_z P(z)e^{-c d(y,z)}.
$$
By the triangle inequality $F$ is $c$-Lipschitz. It is nonnegative and bounded by $c$ times the maximum distance between two possible observations, hence by $O(cN)$ since each encoding has only $O(N)$ nonzero entries. Summing over all binary strings bounds $\sum_y e^{-F(y)}$ by $(1+e^{-c})^{|I|}$. Consequently
$$
 H(P)\ge E_P F,\qquad E_Q F\ge H(Q)-|I|e^{-c}                 \tag{3}
$$
for every comparison law $Q$. The first inequality keeps the term $z=y$. The second follows by normalizing the weights and using nonnegativity of divergence. Choose $c$ a sufficiently large constant times $\log N$ for the last error to be $o(1)$. Invariance of $P$ under permutations within types implies invariance of $F$. The finite [code length estimate](../../lean/lean-4.34.1/Response/Observation/Code.lean) and [binary encoding bound](../../lean/lean-4.34.1/Response/Observation/Hamming.lean) apply to arbitrary observation laws with no hypotheses on their supports.

Condition on all words at the larger size. For fixed orbit counts average $F$ over the compatible uniform pairing and the pins, calling the result $F_w$. Restrict first to word and request counts within a small fixed multiple of $H$ of their means, small enough to leave at least a positive constant times $H$ holes of each symbol. One replacement of an orbit by another changes $F_w$ by $O(\log N)$. Delete a uniformly chosen edge of the first orbit and add a uniform pair of the new orbit from the holes. Symmetry within symbol classes gives the correct law. Couple the pins by a bijection of hole sets fixing the common holes. Only $O(T/H)$ pins change in expectation.

For the use of (1), one can take the test of a first difference to be zero outside a slightly larger good region. All its other increments involve at most $h$ further sockets, so on the smaller region it is unchanged. The resulting exceptional error is $o(1)$ even multiplied by $O(N\log N)$, by bounded-summand concentration. Alternatively the count function is Lipschitz on the good rectangular region, since between equal-total vectors one can move a unit from a surplus coordinate to a deficient one without leaving their coordinate ranges. Extend by the same minimum construction and truncate to the original range.

## 4. Forgetting which vertices are new

Use the shared base from §4 of the observation bound, with $m=K-b$ requested pairs. The repair experiment appends $b$ independent pairs as there. In the addition experiment attach all $h$ new sockets to old holes. Sample the base pins before either completion. The chance of any pin being used is $O(Th/H)$, so moving the affected pins to the final pool costs $o(1)$ in entropy. For a precise coupling, map uniform old holes to uniform surviving holes by keeping survivors and redrawing each removed choice independently among survivors. The expected number of changed records is $O(Th/H)$. Conditional entropy in either direction is $o(1)$ by encoding the edit indicator first, then at most a constant times $\log N$ bits per edit including the indices. This also works for the repair observation carrying its list of distinguished oriented edges.

Randomly relabel within public types after addition and forget the permutation. This does not decrease entropy and leaves the expected value of $F$ unchanged. In the relabelled experiment first draw all words independently, then choose the new vertices uniformly within type. As throughout, conditioning on sufficient supplies changes the following estimates by $o(1)$ on the stated scales. Conditional on all words $w$, let $V$ count the orbits of the $h$ new sockets, one orbit per socket. Let $U$ count $h$ new independent requests with the orbit law induced by $p$. Both are independent of $C_m$. **Given the words**, the conditional mean of $V$ is the fraction $B/(n+B)$ times the orbit histogram of all sockets. Its expected $\ell^1$ difference from $EU$ is $O(n^{-1/2})$ by bounded variances of the independent words. Equation (2) thus gives
$$
 E F_w(C_m+V)=E F_w(C_m+U)+O(n^{-1/2}\log N)+o(1).
$$
The term on the right is $E_P F$ up to $o(1)$.

For the left term, condition also on the designated new vertices. At counts $C_m+V$ the addition matching is uniform subject to every new socket being paired to an old socket. Indeed the group preserving symbols and old or new status acts transitively, and removal of the new edges leaves precisely the base counts. Under the unrestricted uniform law a new hole or a pair of new sockets has probability $O(H/n+1/n)$ in total. On that event make the bounded number of switches of §4 of the observation bound, with uniform tie-breaking, matching new holes first and then removing new-new edges. Each occupied orbit has order $n$ old-old edges available. Equivariance gives the required restricted law. The expected change of $F$, including coupled pins, is $O((H/n+1/n)(1+T/H)\log N)=o(1)$.

Apply (3) with the relabelled addition law. The target entropy is at least the entropy of the original labelled addition experiment minus $o(1)$. This one-sided comparison suffices. The repair experiment gives the target at $n$ with the uniform distinguished list as before. Subtract the two augmented entropies using §1. The ordinary matching entropy changes by the list entropy plus $o(1)$ by the factorial formula with fixed $b$ and unchanged $H$. The reference pin entropy has zero change because $T,H$ are fixed. We obtain
$$
 D^+_{n+B}-D^+_n\le B E J(\Gamma)+o(1).
$$
Telescoping proves the same upper bound (1) of [the observation argument](observation.md), and the joint-posterior tests in its (2) still apply. For the upper limit one may bound by the supremum over accumulation points of the bases in these triangular arrays, since $H/n\to0$ uniformly and $T\to\infty$. The reverse inequality for the entropy increment is unnecessary.

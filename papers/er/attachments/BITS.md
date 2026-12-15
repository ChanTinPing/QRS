# One bit per supported set

Here is a deterministic form of the multiplicity estimate in [ER III §2](ER-PRUNING.md). It works for labelled sockets of a multigraph, retaining both the direction and the identity of each occurrence of a repeated edge.

Let $N$ be the number of sockets, $n$ the number of vertices, and $\bar i$ the reverse of $i$. Write $j\to i$ if $j$ ends where $i$ starts and $j\ne\bar i$. Call a nonempty set supported if each of its elements has a predecessor in the set. Let $B$ be any set of sockets meeting every supported set of size less than $g$, with $g\ge1$. For instance take all sockets on short closed nonbacktracking walks. Indeed, following predecessors within a finite supported set must eventually repeat a socket.

For a valid warning assignment, call an edge residual if the lists of its endpoints intersect. Both endpoints are then soft. Let $D$ consist of vertices reached by sockets of supported sets made up of residual sockets. A socket in such a set has an arbitrarily long nonbacktracking history. In a finite forest no such set exists. In particular $D$ is contained in the cyclic residual components, including loops and double edges.

Fix any full colouring $f$, allowing conflicts. Among assignments with $f$ in the respective lists everywhere and $|D|\le r$, let $M$ count assignments of warnings to sockets. Then, for every $0<t\le1$,
$$
 M\,t^r\ \le\ (1+t)^n\,2^{|B|+\lfloor N/g\rfloor}.                 \tag{1}
$$
There is no factor depending on the colour alphabet. With $N=O(n)$, $r=o(n)$ and $|B|=o(n)$ for every fixed $g$, this gives $M\le\exp(o(n))$. Take the upper limit first at fixed $t,g$, then let $t$ decrease to zero and $g$ increase to infinity.

## Recording the exceptional vertices once

Take two assignments admitting the same $f$. If a vertex is soft in the first and hard in the second, a colour from its first list other than its new hard colour must be sent to it in the second. That colour is the value of $f$ at the sender. It therefore lies in both first lists along the edge. Continue backwards. The sender is soft in the first assignment, and its outgoing hard letter in the second forces an alternative input even after excluding the reverse socket. Every step is residual in the first assignment.

In fact the set of all second-assignment hard transmissions whose colour belongs to the recipient's first list has this predecessor property. Thus each vertex soft only in the first assignment belongs to its $D$. Every vertex in $D$ is soft. If the two records of $D$ agree, the sets of soft vertices agree in both directions, and $f$ supplies every hard centre. See [unique_centre](../../../lean/lean-4.34.1/Response/ER/Distinguish.lean).

## Fixing the remaining bits

Fix the centres. A soft vertex sends a wildcard. A hard vertex sends its colour to every soft neighbour. Adjacent hard vertices have distinct colours. On a hard-to-hard socket $i$, the sender transmits its colour exactly when some $j\to i$ sends the destination's colour. This follows by deleting the reverse input and asking if that colour is still present. Encode these hard transmissions by bits, setting all other bits to zero. For this step restrict $j\to i$ to predecessors with starting centre equal to the destination centre of $i$. The bits satisfy
$$
 b_i=\bigvee_{j\to i} b_j .
$$
[SendBit](../../../lean/lean-4.34.1/Response/ER/SendBit.lean) proves this relation and injective recovery on valid assignments. It is enough that every actual assignment gives such a fixed point.

Keep the bits on $B$. Among remaining sockets, take an inclusion-minimal supported set for the restricted relation whenever one exists. All fixed points are constant on that set. If a zero occurs, its predecessors must be zero, so the zeros within the set themselves form a nonempty supported subset. Retain one bit and remove the entire set. Each removal costs at most one bit for at least $g$ sockets. At termination, two assignments agreeing on the recorded bits must agree everywhere, since their disagreement set, if nonempty, is supported. This argument avoids enumerating strongly connected components. See [Circuit](../../../lean/lean-4.34.1/Response/ER/Circuit.lean) and [Pack](../../../lean/lean-4.34.1/Response/ER/Pack.lean).

Finally $\sum_{|D|\le r}t^r\le\sum_D t^{|D|}=(1+t)^n$. Combining the two encodings proves [(1)](../../../lean/lean-4.34.1/Response/ER/Multiplicity.lean). The size assumptions on exceptional sets for the random profiles are separate probabilistic inputs.

## Returning to a near-colouring

[Leaf removal](../../../lean/lean-4.34.1/Response/ER/Leaf.lean) works on the sockets themselves. In any nonempty subset of the vertices outside $D$ some vertex has at most one incoming residual socket from within the subset. Otherwise every internal residual socket has a predecessor other than its reverse. That would put its destination in $D$. A residual loop would also put its vertex in $D$, since a paired socket is distinct from its reverse.

Remove the vertex, colour recursively and put it back. When a residual constraint remains, the two available colours suffice. If a conflict survives it must be a residual edge and **both** endpoints must belong to $D$. Indeed a nonbacktracking history reaching one endpoint either extends across the edge or already passed through the other endpoint just before reaching it. At each isolated soft vertex one can [choose two letters independently](../../../lean/lean-4.34.1/Response/ER/Choices.lean). With $b$ such vertices this gives at least $2^b$ extensions before imposing any balance tests.

[Realize](../../../lean/lean-4.34.1/Response/ER/Realize.lean) uses the permutation of sockets in the actual count. Each pair internal to $D$ is charged with its multiplicity. It suffices for this step to control that number, with no assumption on maximum degree.

## Testing many balances at once

Let $\Omega$ be the finite set of list extensions with conflicts allowed only on edges internal to $D$. Partition the vertices into blocks $B_j$ so that every residual edge still enforced stays in one block. For example take components after removing those internal edges. Write $\mu_v$ for the marginal at $v$ of the uniform law on $\Omega$. Fix any $q$ functions $f_t(v,c)$ in $[0,1]$. If
$$
 2q\sum_j |B_j|^2\le a^2,\qquad a>0,
$$
at least half the extensions simultaneously satisfy
$$
 \left|\sum_v f_t(v,c_v)-\sum_v\sum_x\mu_v(x)f_t(v,x)\right|\le a .
$$

Indeed take two copies of an extension. Swapping a single block between copies is a bijection of $\Omega^2$. Thus the covariance of tests at two vertices of distinct blocks is zero, by moving just the first observation to the other copy. Every remaining covariance is at most one. Sum the resulting second moment over $t$ and count failures. See [Balance](../../../lean/lean-4.34.1/Response/ER/Balance.lean), [Component](../../../lean/lean-4.34.1/Response/ER/Component.lean) and [Fair](../../../lean/lean-4.34.1/Response/ER/Fair.lean).

In particular one can test a colour and degree simultaneously. This estimate centres at the actual conditional means. Identification of those means with symmetric frequencies uses the local convergence in ER III. The block condition costs $o(n^2)$ for a fixed number of tests once the largest block is $o(n)$, so the tolerance can tend to zero as a fraction of $n$.

## Counting pairs

Use the preceding family of extensions separately for each assignment. Suppose $s$ is a set of pairs of eligible assignments and every resulting pair of tested extensions lies in $w$. If each assignment has at least $b$ isolated soft vertices and satisfies the bounds in (1), then
$$
 |s|\,(2^b t^r)^2\ \le\ |w|\,(2(1+t)^n2^{|B|+\lfloor N/g\rfloor})^2 .
$$
Count incidences in both directions. Each pair on the left gives at least $(2^b/2)^2$ incidences, and each pair on the right has at most $M^2$ preimages using the uniform bound (1). The proof allows $b=0$. See [Double](../../../lean/lean-4.34.1/Response/ER/Double.lean) and [Fibre](../../../lean/lean-4.34.1/Response/ER/Fibre.lean).

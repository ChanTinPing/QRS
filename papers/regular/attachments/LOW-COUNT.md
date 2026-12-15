# Low pairs on a finite pairing

[Low.low_count](../../../lean/lean-4.34.1/Response/Regular/LowAverage.lean) connects [the low-overlap theorem](LOW-OVERLAP.md) to the same pairing sample space as [typed moments](TYPED-MOMENTS.md). Put $d=n+1$, $N=|V|$, $k=|C|$ and

$$
R=\log Z_d-\frac d2\log q.
$$

Fix the input and suppose the low-overlap theorem holds with cap parameter $5\delta$. For every $\epsilon>0$ there is $r>0$ so that for all large admissible $N$, all compatible types of width $0<t\le r$, and any subfamily of the valid messages of that type, the expected number of ordered low pairs in the subfamily is at most $e^{N(2R+\epsilon)}$. The subfamily can depend on the pairing.

## Exact entropy identity

Write $\nu$ for the law on pairs of valid star words and $H$ for its port law at a uniformly selected slot. Each port has an outgoing label $a$ and an incoming label $b$, each label consisting of two letters. Let $S$ be the product star law and $J$ its port law. For $L(a)$ the sum of the two log letter weights, one has

$$
\log S(x)=\sum_{i=1}^d L(b_i)-2\log Z_d,
\qquad \log J(a,b)=L(a)+L(b)-2\log q
$$

on the respective supports. Every valid star word has positive weight, so deletion of zero cells in $J$ also deletes only zero cells in $H$. For symmetric $H$, its two expectations of $L$ coincide. Thus

$$
\mathcal H(\nu)-\tfrac d2\mathcal H(H)
=2R-D(\nu\Vert S)+\tfrac d2D(H\Vert J).
$$

[WordLog](../../../lean/lean-4.34.1/Response/Regular/WordLog.lean) and [LowCosts](../../../lean/lean-4.34.1/Response/Regular/LowCosts.lean) verify both formulas and the cancellations, including zero cells. When both star marginals are exact and each hard centre cell is at most $5\delta/(k-1)$, a positive excess over $2R$ would force $\nu=S$ by low-overlap uniqueness, then $H=J$ by the port identities. This proves [the exact bound](../../../lean/lean-4.34.1/Response/Regular/LowExact.lean).

A sequence violating the bound with fixed positive slack and widths tending to zero has a subsequence converging in the finite probability simplex. Marginals, port entries and centre cells converge by finite summation. Entropy is continuous at the boundary as well. This gives [the uniform width](../../../lean/lean-4.34.1/Response/Regular/LowRobust.lean) with slack $\epsilon/2$ at fixed $k,d$.

## Count the words, then the matches

For a fixed pairing, encode the two incoming words together at each vertex. Their outgoing messages are determined by slot deletion. A low cell in the measured matrix satisfies $k\,\nu_{ij}\le 5\delta$, which implies the required cap. Compatibility of the two messages makes opposite sockets carry reversed double ports. Hence their histogram is symmetric, including when a pair lies within one vertex. [The cover](../../../lean/lean-4.34.1/Response/Regular/LowCover.lean) counts every low pair using a pool of words independent of the sampled permutation. Dropping every extra cut in this cover is legitimate for an upper bound.

For each type $\nu$ the word count is at most $e^{N\mathcal H(\nu)}$ and the matching probability at most $(Nd+1)^{|B|}e^{-Nd\,\mathcal H(H)/2}$ for port alphabet $B$. Here the number of ordered pairs of slots being matched is $Nd/2$. These bounds follow from the finite type formulas, without requiring evenness of individual cell counts. There are at most $(N+1)^{|A|}$ types for the double star alphabet $A$. [LowTypes](../../../lean/lean-4.34.1/Response/Regular/LowTypes.lean) and [LowCount](../../../lean/lean-4.34.1/Response/Regular/LowCount.lean) apply the two estimates and absorb both polynomial factors in the second $\epsilon/2$.

This controls exponential rates. The Gaussian factor and the joint cycle limits needed for sharp small subgraph conditioning remain separate questions.
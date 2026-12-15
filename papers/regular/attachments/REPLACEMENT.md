# Simultaneous replacement at a fixed parameter

A fixed-parameter substitution, in the spirit of the subtree replacement problem for hierarchical evaluations, gives an exact version of the linear cancellation in [Warning II, §4](WARNING-LOW.md). The environment for the two changed sites must be shared. No classification theorem for positive responses is assumed. Hard constraints can set factors to zero, and the increments can have either sign.

Order the sites. On one sampled word let $1+v_i$ be the ratio of the new factor to the old factor at site $i$. The increments are evaluated on that **same word**. Then
$$
 \prod_i(1+v_i)=1+\sum_i v_i+
 \underbrace{\sum_{i<j} v_i v_j \prod_{k<i}(1+v_k)}_{R_2}.
$$
Indeed, first partition the nonconstant terms by their greatest modified position $j$. Expand the remaining prefix once more, now according to its greatest modified position $i$. All terms of order at least two are accounted for. [Replace](../../../lean/lean-4.34.1/Response/Regular/Replace.lean) proves both steps for any finite totally ordered set. The identity is polynomial, including at $v_i=-1$.

For the planted star law write $\mu^0$ for the centre law and let $G_a$ be the conditional mean of the product given centre $a$. Put $J_a=\mathbb E[\sum_i v_i\mid a]$. For any positive-mass centre,
$$
 G_a=1+J_a+\mathbb E[R_2\mid a].
$$
Use $v_i=g_u(b)/P_u^0(b)-1$ on a port $(u,b)$. If $g_u$ and $P_u^0$ have equal total mass and the former is supported on the latter, their weighted increments sum to zero with weights $\mu_u P_u^0(b)$. No law is conditioned on a zero-probability port. The port identity and the tower rule now give
$$
 \sum_a\mu^0_a J_a=0,\qquad
 \log G_a-J_a\le\mathbb E[R_2\mid a]\quad(G_a>0).
$$
These assertions are [conditional_replace, relative_increment and replacement_log](../../../lean/lean-4.34.1/Response/Regular/ConditionalReplace.lean).

Thus one can use the centred term in [the summation estimate](SUM.md) without differentiating a family of conditional laws. On a regular row only a one-sided upper bound on the conditional pair remainder is needed. In a direct proof with prefixes, the unmarked sites before $i$ have new weights, and the other unmarked sites have old weights. They must be estimated in that common environment. The identity alone does not give a bound with the scale of (16). The homogeneous interpolation proof in the mathematical manuscript remains available and has the same remainder, since $J_a$ is also the derivative at zero.
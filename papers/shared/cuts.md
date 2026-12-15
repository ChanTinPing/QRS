# What to retain at a cut

A cut separates a completed part of a probability tree from the queries that remain above it. In a colouring problem the question is concrete. After observing a random set of surviving colourings, how much mass will remain if we add one of several possible constraints?

## One number and a matrix

Index all proposed endpoints, including auxiliary colour distributions, by $i$. Retain an unnormalised mass $W\ge0$ and a positive semidefinite real matrix $G$ with $0\le G_{ij}\le W$. The predicted mass after a query is
$$
 B_{ij}=W-G_{ij}.
$$
For a pair of actual vertices this can be an upper bound. For a vertex and an auxiliary endpoint, and for two auxiliary endpoints, the colouring construction gives equality. See [the forced-colour construction](../er/attachments/SURVIVAL.md). When no colouring survives, both $W$ and $G$ are zero.

For any probability vectors $p,r$ on the same index set we have
$$
 p^\top Bp+r^\top Br-2p^\top Br=-(p-r)^\top G(p-r)\le0.
$$
Upper estimates on the two same-side blocks and a lower estimate on the cross block suffice for the corresponding one-sided conclusion about the actual masses. The underlying mass alone would lose this distinction.

## What passes through a layer

* **Branching.** With common nonnegative weights, sum the masses and sum the matrices. Positive semidefiniteness and the entry bounds persist.
* **Changing scale.** For $\alpha=2^{-m}$ carry $W^\alpha$ and the matrix with entries $W^\alpha-B_{ij}^\alpha$. At positive mass divide $G$ by $W$. The entrywise transformation $x\mapsto1-\sqrt{1-x}$ preserves positive semidefiniteness by iteration of $H\mapsto(G/W+H\circ H)/2$ from zero. Compose it $m$ times and restore the scale. At zero mass there is no division.

These two operations can be repeated at arbitrary finite depth, with different powers at different levels. Both are increasing on the predicted masses. Thus the same directions of the one-sided estimates persist, and the quadratic comparison can be used at the root. A mixture of comparisons still obeys the inequality when applied to a common pair of endpoint laws.

To connect this calculation to hierarchical evaluation, write $W=e^{-yX}$ at scale $y>0$. Taking the average of $W$ computes the exponential coordinate of $-\log \mathbb E e^{-yX}/y$. Passing to scale $y'$ raises the coordinate to the power $y'/y$. The Lean result here covers ratios $2^{-m}$. This forward calculation makes no classification assumption about all possible evaluation rules.

## A simultaneous error bound

Suppose at every updated position the old and new masses and **each** predicted pair mass bound one another within a factor $e^\delta$, with the same parameters. Then a common weighted sum retains that factor, and taking the power $\alpha$ changes it to $e^{\alpha\delta}$. Take the largest incoming error at a branching node. The number of altered positions contributes no factor. Zeros are permitted when the corresponding entry on the other side is also zero. This comparison requires stronger input than control of separate averaged readings of each subtree.

[Cut.lean](../../lean/lean-4.34.1/Response/ER/Cut.lean) verifies the matrix construction, both operations and the comparison. [CutError.lean](../../lean/lean-4.34.1/Response/ER/CutError.lean) verifies the one-sided simultaneous bound. Interchanging the two inputs gives its reverse. In the [ER calculation](../er/attachments/SURVIVAL.md) the cut sits between private random marks and the public graph. In a random greedy process the cut may instead need the entire record of earlier queries. The matrix rule applies when the required positive semidefinite loss bound has been proved.

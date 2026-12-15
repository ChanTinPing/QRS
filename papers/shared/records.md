# From a record to a variational bound

A vertex sends a warning to a proposed neighbour. The warning can say red, green, blue or no forced colour. If several records are consistent with red, can we combine them before propagating the warning? This question separates three operations that look much the same in a recursion. They act on different objects and require different proofs.

We call this local framework [Query–Response Systems (QRS)](../qrs/README.md). A query supplies information about a hidden answer. A response computes how much mass each possible answer retains through a change in the constraints.

## Combining records

Fix the information already public. Write $I$ for a hidden answer, $Q$ for a record, and $W_i=\Pr(I=i\mid Q)$ for the posterior vector. A branch of probability $s$ carries the mass vector $x=sW$. To forget which of two disjoint branches occurred, add their mass vectors.

Let $T$ return a vector of nonnegative output masses. Forgetting a branch before or after a local operation must give the same answer when only the retained input matters. In a slot which can be replaced separately, this requirement is
$$
 T(\ldots,x+x',\ldots)=T(\ldots,x,\ldots)+T(\ldots,x',\ldots).
$$
For finite alphabets and finitely many slots this is equivalent to the following representation by a nonnegative table.
$$
 T_i(x_1,\ldots,x_d)=
 \sum_{a_1,\ldots,a_d} K(i\mid a_1,\ldots,a_d)\prod_j x_j(a_j).
$$
Indeed on each coordinate ray a nonnegative additive function is monotone. Its values at rational multiples are determined by additivity, so rational approximation from both sides gives every real multiple. Expanding one slot at a time gives the formula. Inputs concentrated on single answers recover the table, and the formula implies the merging property.

The table describes what happens to completed answers. In colouring, reject if every colour occurs among hard warnings. Otherwise report the unique missing colour if it exists, and the wildcard if several are missing. In the clause problem reject contradictory requirements on the central bit and record the outgoing warning. For these rules the table can be read directly. There is no need to reconstruct it by the characterization above.

Two copies of the **same** answer share their source. For example, an equality test on two readings of one fair bit always succeeds. Giving the two slots independent fair inputs predicts probability $1/2$. One can pass their joint answer as one input instead. The cost of replacing a joint answer by two fresh draws is part of the proof for the model. The same issue arises for a repeated clock in the [cube process](../cube/README.md).

## Conditioning on success

For probability inputs define $Y=T(W_1,\ldots,W_d)$, $Z=\sum_i Y_i$ and $R=Y/Z$ on success. A zero value of $Z$ contributes zero mass. Suppose the reference records are independent conditional on the public data, with $E[W_j]=q_j$ in this experiment. Set $Y_0=T(q_1,\ldots,q_d)$ and $Z_0=\sum_i(Y_0)_i>0$. For any bounded test $f$, the law update is
$$
 \int f\,d\mathcal T= E[(Z/Z_0) f(R)] .
$$
The table and conditional independence give $E[Y]=Y_0$. Taking $f=1$ gives total probability one, and taking coordinate functions gives mean $Y_0/Z_0$. This is calibration. A stationary law for the public inputs is an additional condition if one wants to iterate on the same space.

For [a binary example](../../lean/lean-4.34.1/Response/QRS/Examples.lean), keep exactly the outcomes in which two bits differ. The first bit is fair and revealed. The second is independent and equals one with probability $1/4$. The two first-bit records survive with probabilities $1/4$ and $3/4$, so the retained first bit has mean $3/4$. Averaging the two normalized posteriors equally would give $1/2$.

The order of sampling matters even for public data. If a separate conditional experiment is run at each public value, use its own $Z_0$. If instead the whole sample is filtered once, the public values themselves are reweighted in proportion to $Z_0$. In the [fixed-block comparison](fixed-block.md), conditioning and averaging must also be distinguished at the level of graph laws.

## Which conclusions require more?

The [posterior calculation](posterior-gram.md) explains why an entropy appears when a new group of warnings is inserted. It uses the actual compatibility of the edge or clause, a matching insertion at the star and the distribution of the old star after marking. Calibration cancels one term. It cannot provide any of those three inputs.

For 3-SAT there are two routes from a local update to a statement about maximizers. They share the clause entropy calculation and diverge at the site term.

| Inference | Additional facts used | Lean proof for 3-SAT |
|---|---|---|
| The output is an admissible law | The two arms have the specified independent Poisson experiments, positive prior denominators and a regular stationary prior | [Tilted output](../../lean/lean-4.34.1/Response/SAT/Positive.lean) |
| The clause entropy in a signed direction is a sum of squares | The product form of the forbidden event, calibration and an integrable bound | [Clause Gram identity](../../lean/lean-4.34.1/Response/SAT/Gram.lean) |
| A maximum exists and every maximizing channel is fixed | Compactness, continuity, a positive rate, the insertion derivative and separation of channels by the weighted moments for a nontrivial prior | [Derivative route](../../lean/lean-4.34.1/Response/SAT/Optimize.lean) |
| One whole update increases the score by at least the weighted gaps | Convexity along a mixture of the two **pair laws**, proved using a second Poisson mark | [Full step](../../lean/lean-4.34.1/Response/SAT/Whole.lean) |
| The stationary score is at most zero | Bounds on the distinct regions of the stationary channels, including both endpoints | [Reduction to sign tests](../../lean/lean-4.34.1/Response/SAT/Faces.lean) |
| A density below the proposed threshold is satisfiable with high probability | A comparison with actual formulas, control of the energy at the boundary and transfer to proper clauses | [Graph and model status](../../VERIFICATION.md) |

Here the full step gives another way to exclude a moving maximizer once the weighted gaps separate channels. The derivative route does not use this full step. The proof of convexity itself uses the two-mark calculation and makes no assumption that a maximizing channel is fixed. For a degenerate prior a vanishing square can leave some coordinates undetermined. Any proof that replaces strictness by a choice of a fixed representative would have to justify that choice separately.

In colouring the [missing-colour calculation](../../lean/lean-4.34.1/Response/ER/Star.lean) gives a positive denominator and the one-letter update. A signed entropy calculation for a proposed posterior functional does not by itself transfer to the ordinary graph model. In the regular model the number of incoming positions after marking is fixed. In the Poisson model the remaining number again has its original Poisson law. Transferring a derivative between the two without changing the marked experiment would give the wrong equation.

The [other studies](../../README.md) need only the parts of this reasoning appropriate to their experiments. The greedy proofs track histories of rejected tests and the legality of future choices. The dense colouring proof compares counts of partitions in the same graph. The three operations above explain the conditioning in the sparse local calculations. They supply no general assertion that a large finite graph has independent branches.

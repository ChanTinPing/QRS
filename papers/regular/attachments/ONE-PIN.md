# Two marked slots and at most one pinnable colour

In [SELECTED](SELECTED.md) the factor $(dD)^2$ bounds the sum over the two slots of the second derivative. A colour selected on a hard coordinate can be fixed at a slot. A colour selected on a wildcard coordinate is absent and cannot be fixed. For $I,J$ the two selected sets put
$$
 h=\mathbf1_{a_1\ne *}|I|+\mathbf1_{a_2\ne *}|J|,\qquad
 E=\left|\sum_{x_1\notin I,\ x_2\notin J} (g_a(x)-P_a(x))\right|.
$$
We strengthen [uniform_selected](../../../lean/lean-4.34.1/Response/Regular/UniformSelected.lean) by replacing the factor $(dD)^2$ whenever $h\le1$ by
$$
 \min\{(dD)^2,\ 2(dE)(dD)\}.
$$
The finite cost in [RefinedCost](../../../lean/lean-4.34.1/Response/Regular/RefinedCost.lean) is always bounded above by the old cost, so the [tail estimate](AVOIDANCE.md) is unchanged.

## Proof of the improvement

The pin code places each selected colour at most once. The wildcard view places no colours. Hence at most one slot can have a nonempty pair of pin sets if $h\le1$. In particular one of the two distinct marks has the empty pair, by [StarSinglePin](../../../lean/lean-4.34.1/Response/Regular/StarSinglePin.lean).

Replace the derivative at that mark by its value at the two false flags, independent of both flags. For an empty pair this leaves the signed slot sum unchanged. For any nonempty pair it annihilates the mixed difference in the replaced weight. The resulting discounted charge at the mark is at most $E$, by [Frozen](../../../lean/lean-4.34.1/Response/Regular/Frozen.lean). The other mark still costs $D$. The same [placement argument](SLOT-CHARGES.md) bounds the product at all other slots by the usual exponential factor, by [FrozenBound](../../../lean/lean-4.34.1/Response/Regular/FrozenBound.lean).

Sum over both possible choices of the empty mark, allowing double counting when both are empty. [SingleMark](../../../lean/lean-4.34.1/Response/Regular/SingleMark.lean) and [SingleBlock](../../../lean/lean-4.34.1/Response/Regular/SingleBlock.lean) give the stated improvement, with $d(d-1)$ bounded by $d^2$. [SelectedBounds](../../../lean/lean-4.34.1/Response/Regular/SelectedBounds.lean) integrates it into the actual capped test.

This avoids the square of the switched derivative at one pinnable colour. The remaining signed sums must still be estimated over the selected colour sets.
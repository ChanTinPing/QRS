# Summing all selections on a regular row

Use the notation of [SIGNED](SIGNED.md), [ONE-PIN](ONE-PIN.md) and [AVOIDANCE](AVOIDANCE.md). Here $d$ is the number of slots and $k$ the number of hard colours. Let $s$ be the number of wildcard centre coordinates. Assume the unmarked input distribution has marginal mass at least $b$ at every eligible hard letter of each coordinate and mass at most $h\ge0$ at every eligible joint cell. These are finite conditions on the specific row at the interpolation parameter.

Choose $q+1=2n$, $u\ge1$, $y\ge0$ and $0\le\rho\le1$ satisfying
$$
 2Me\exp\{-d(b-qh/4)\}\le y\rho .
$$
For all hard letters $i,j$ define
$$
 L(v)=qWy\sum_i(\sum_x v(i,x))^2,\quad
 R(v)=qWy\sum_j(\sum_x v(x,j))^2,\quad
 C(v)=q^2Wy^2\sum_{i,j} v(i,j)^2,\qquad W=(1+y)^{2k}.
$$
The inner line sums include the wildcard. With $v_a=g_a-P_a$ and the four masks $a_m$, put
$$
 A=4(L(v_a)+R(v_a))+2C(v_a),\qquad
 B=16(L(v_{a_L})+R(v_{a_R}))+1152\sum_m C(v_{a_m}).
$$
Let $V=4\sum_m\sum_x|v_{a_m}(x)|$. [regular_sum](../../../lean/lean-4.34.1/Response/Regular/RegularSum.lean) bounds the entire sum of refined costs in [uniform_selected](../../../lean/lean-4.34.1/Response/Regular/UniformSelected.lean) by
$$
 e^2 d^2\left[
 \rho^{2s}\left(A+2\rho^2(4A+B)\right)
 +\frac{2V^2}{u^n}\exp\{ku(1+2Me)^2 e^{-db}\}
 \right].
$$
The prefactor $256k^{2s}$ in the bound on the logarithmic remainder still multiplies this expression. The tail term follows from [set_tail](../../../lean/lean-4.34.1/Response/Regular/SetTail.lean).

## The three hard selection counts

Let $r=|I|+|J|$ and $c$ be the total number of letters selected on hard coordinates. Every wildcard coordinate selects at least two letters, so $r\ge2s+c$. For $r\le q$ the exponential estimate gives an overall weight at most $e^2(y\rho)^r$ before the two derivative charges. The cost after removing $d^2$ satisfies the following bounds.

* If $c=0$, selecting a letter never changes the centre. All active mixed differences vanish, giving $D\le E$ by [NoHardPin](../../../lean/lean-4.34.1/Response/Regular/NoHardPin.lean).
* If $c=1$, use the improved $2ED$ from [ONE-PIN](ONE-PIN.md). The remaining factor $\rho$ pays for the mixed product by $2\rho ED\le E^2+\rho^2D^2$.
* If $c\ge2$, the remaining factor already supplies $\rho^2 D^2$.

[MarkSquare](../../../lean/lean-4.34.1/Response/Regular/MarkSquare.lean), [GradedMark](../../../lean/lean-4.34.1/Response/Regular/GradedMark.lean) and [ShortMark](../../../lean/lean-4.34.1/Response/Regular/ShortMark.lean) thus give the common bound
$$
 e^2 d^2\rho^{2s}y^r(E^2+\rho^2D^2).
$$
First substitute the signed estimates for the admissible sets. Only then enlarge the summation to all hard subsets as in [ShortSum](../../../lean/lean-4.34.1/Response/Regular/ShortSum.lean). This order matters because the switched-line identities use eligibility.

## Weighted subset moments

Deleting a distinguished letter injects the collection of subsets containing that letter into all subsets. With weight $y^{|I|}$ their total mass is at most $y(1+y)^k$. Applying this in each coordinate bounds the mass of subset pairs selecting a specified line by $Wy$ and a specified intersection cell by $Wy^2$. See [WeightedSelections](../../../lean/lean-4.34.1/Response/Regular/WeightedSelections.lean), [SubMean](../../../lean/lean-4.34.1/Response/Regular/SubMean.lean) and [CellWeight](../../../lean/lean-4.34.1/Response/Regular/CellWeight.lean).

By Cauchy–Schwarz, each squared selected line sum costs at most $q$ times the sum of the squares, and the squared selected cell sum costs at most $q^2$ times that sum. [MeanCells](../../../lean/lean-4.34.1/Response/Regular/MeanCells.lean) proves exactly the bounds $L,R,C$ above. [ShortRules](../../../lean/lean-4.34.1/Response/Regular/ShortRules.lean) and [SelectionMoments](../../../lean/lean-4.34.1/Response/Regular/SelectionMoments.lean) combine them by $(x+y)^2\le 2(x^2+y^2)$ and $(\sum_m x_m)^2\le4\sum_m x_m^2$. This proves [regular_short](../../../lean/lean-4.34.1/Response/Regular/RegularShort.lean).

For $q=127$, $y=1/k$ and $u=k^{3/4}$, the illustrative regime in [AVOIDANCE](AVOIDANCE.md) permits $\rho=k^{-1+o(1)}$ if the relative marginal and cell errors vanish. Fixed errors instead give a fixed small loss in the power of $k$. The formula keeps all constants explicit. It remains to bound the actual signed line and cell norms and variation by the energy, to verify the regularity conditions where used and to control exceptional rows.
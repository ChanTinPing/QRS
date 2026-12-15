# Complementary soft caps in joint coordinates

The following scalar inequalities apply to regular graphs and to the bulk–bulk transitions in [ER V (15)](../../er/attachments/ER-BUDGET.md). They allow distinct endpoint masses. Let $r,s$ be the positive row masses, $J$ the compatibility kernel, $x$ the empirical joint mass, $y=Jrs$, $P$ a common conditional cap and $A=rP$, $B=sP$. The scalar comparisons use
$$
 x,y\ge0,\qquad 4y\le A,B,\qquad xy\le AB .
$$
By [cap_ready](../../../lean/lean-4.34.1/Response/Regular/CappedGauge.lean) these follow from $J\ge0$, $4Js,4Jr\le P$ and $Jx\le P^2$. In the regular model take $P=\log^{10}(k-1)/(k-1)$. Eventually $P\ge16/k$, $r,s\le 2/k$, $J\le2$ and $x\le8/k^2$. See [frequency bounds](PORT-CAPS.md), [JointCaps](../../../lean/lean-4.34.1/Response/Regular/JointCaps.lean) and [uniform_joint_caps](../../../lean/lean-4.34.1/Response/Regular/UniformJointCaps.lean).

With $g=\sqrt{xy}$ write
$$
 U=\max\{\min(g,A),xy/B\},\qquad V=\max\{\min(g,B),xy/A\}.
$$
The field convention assigns zero to a quotient by zero. If neither cap binds, both values are $g$. If $A<g$, then $A>0$ and $U=A$, $V=xy/A\le B$. The other case is symmetric. Thus $UV=xy$ even at the boundary. The conditional masses $U/r,V/s$ have product $Jx$ and both respect $P$. See [Capped](../../../lean/lean-4.34.1/Response/Regular/Capped.lean).

If $g>4y$ then $x\ge16y$ and both new masses are at most $x/4$. Otherwise neither cap binds. In both cases
$$
 U+V+\tfrac12(\sqrt x-\sqrt y)^2\le x+y,\qquad
 (\sqrt U-\sqrt y)^2\le(\sqrt x-\sqrt y)^2.
$$
Combining these with the other three directional cases gives [cappedGauge_bounds](../../../lean/lean-4.34.1/Response/Regular/CappedGauge.lean) and its square-root estimate with constant one. On a row with $y\le\epsilon B$, one further has
$$
 |U-y|\le\sqrt y\,|\sqrt x-\sqrt y|+2\epsilon(\sqrt x-\sqrt y)^2.
$$
In the only case requiring the correction, $U=xy/B\le\epsilon x$ and $x\le 2(\sqrt x-\sqrt y)^2$. This verifies the cost of the upward adjustments in [ER V (25)](../../er/attachments/ER-BUDGET.md) cell by cell. See [CapCorrection](../../../lean/lean-4.34.1/Response/Regular/CapCorrection.lean). After dividing by $r$, $\epsilon$ can be taken as $Jr/P$, which is $O(L^{-10})$.

These estimates precede the tiny-row replacement. They do not themselves prove the local word expansion or its weighted remainder.
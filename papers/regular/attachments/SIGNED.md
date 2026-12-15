# Signed line sums for the marked slots

Write $v_a(x)=P_a(x)(T_a(x)-1)$ and suppose $\sum_x P_a(x)T_a(x)=1$. For a signed table $v$ and selected sets $I,J$ put
$$
 R(v)=\sum_{i\in I}\left|\sum_j v(i,j)\right|,\quad
 S(v)=\sum_{j\in J}\left|\sum_i v(i,j)\right|,\quad
 C(v)=\sum_{i\in I,j\in J}|v(i,j)|.
$$
Let $H=R(v_a)+S(v_a)+C(v_a)$. Write $a_L=(*,a_2)$, $a_R=(a_1,*)$ and $a_m$ for the result of applying a mask $m\in\{0,1\}^2$. In the notation of [ONE-PIN](ONE-PIN.md) and [SELECTED](SELECTED.md), [priced_gradients](../../../lean/lean-4.34.1/Response/Regular/PricedGradients.lean) proves the following finite bounds.
$$
 E\le H,\qquad
 D\le 2H+2R(v_{a_L})+2S(v_{a_R})+12\sum_m C(v_{a_m}).
$$
In particular the double mask only occurs on the product of both selected sets.

## Why signs can be kept

Since $\sum v_a=0$, inclusion-exclusion expresses its sum on the complement of both selected strips by the two sums on the strips and their intersection. This gives the bound for $E$ in [ExteriorBound](../../../lean/lean-4.34.1/Response/Regular/ExteriorBound.lean). In the remaining terms, absolute values on each pin assignment are taken **after** summing the letters in its fiber.

To see this, [ChargeDual](../../../lean/lean-4.34.1/Response/Regular/ChargeDual.lean) represents the charge by a test $u$ on the pair of pin sets. Choose the sign of each fiber sum divided by the corresponding power of the discount, so $|u|\le1$. For a slot with switch flags $s,t$ write $f_{st}(x)=P_a(x)(T_{a_{st}}(x)-1)$. Split the dual sum according to which strips the slot hits.

* Outside both, the term is at most $E$.
* On the first strip alone, the coefficient depends only on the first colour and multiplies $f_{10}-f_{00}$. Complete each signed row and subtract the intersection. This costs at most $R(f_{10}-f_{00})+C(f_{10}-f_{00})$. On the second strip alone the analogous expression uses $S$ and $f_{01}-f_{00}$.
* On both, use the cell norm of the mixed difference $f_{11}-f_{10}-f_{01}+f_{00}$.

[SignedCharge](../../../lean/lean-4.34.1/Response/Regular/SignedCharge.lean) verifies this decomposition. For a selected first colour $i$, the hard incompatibility at $a_1$ does not exclude $i$. Consequently
$$
 f_{10}(i,j)=v_{a_L}(i,j)/s(a_1)
$$
for every $j$, where $s(*)=1$ and $s(c)=1-p$ for hard $c$. There is a symmetric equality on selected columns. The multiplier is constant along the line and lies in $[1,2]$ for $0<p\le1/2$. See [SwitchLines](../../../lean/lean-4.34.1/Response/Regular/SwitchLines.lean) and [SwitchLineBound](../../../lean/lean-4.34.1/Response/Regular/SwitchLineBound.lean). The pointwise mask ratio bounds each of the three cell costs by $4\sum_m C(v_{a_m})$, verified in [SwitchedCells](../../../lean/lean-4.34.1/Response/Regular/SwitchedCells.lean). Combining these results yields the displayed inequalities.

The remaining small-set calculation requires averaging the squared line and cell sums over the two subsets and estimating the resulting norms by the pointwise energies.
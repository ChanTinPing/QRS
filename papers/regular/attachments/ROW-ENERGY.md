# From the signed moments to the row energy

For the true capped test put $g=P_a T_a$, $P_a(x)=J_{ax}\mu_x$, $y_x=J_{ax}r_x$, $w=y/\sum y$ and $v_a=g-P_a$. Here $r$ is the empirical port marginal and $\mu$ its reference value. Let
$$
 D=\sum_x(r_x-\mu_x)^2,\qquad
 V_a^2=kD+e_a,\qquad U=160\log^{10}(k-1)/((k-1)t).
$$
The [uniform selected-set theorem](../../../lean/lean-4.34.1/Response/Regular/UniformSelected.lean) now also verifies [ShiftBounds](../../../lean/lean-4.34.1/Response/Regular/SelectedBounds.lean), including the following three estimates **for every centre**, with no regularity requirement. Each of
$$
 \sum_{i\ne *}\left(\sum_j v_a(i,j)\right)^2,\quad
 \sum_{j\ne *}\left(\sum_i v_a(i,j)\right)^2,\quad
 \sum_{i,j\ne *} v_a(i,j)^2
$$
is at most $150000 U V_a^2$. The sum of all cell squares including wildcards is at most $150000 V_a^2$.

## Proof

The margins of $r-\mu$ vanish. Applying the signed kernel estimate on each line and summing gives a bound $16D$ on each full squared line norm of $y-P_a$. The full squared cell norm is bounded by $4D$ since $J\le2$. See [TensorSquares](../../../lean/lean-4.34.1/Response/Regular/TensorSquares.lean).

Let $\alpha=\sum y$. The squared mass discrepancy $(\alpha-1)^2$ is at most $32kD$ by Cauchy–Schwarz over at most $2k$ lines. Moreover $\alpha\ge1/16$. For each projection bin,
$$
 \alpha(w_i-P_i)=(y_i-P_i)-(\alpha-1)P_i .
$$
Since $P_i\le4/k$ and $\sum P_i=1$, all three squared norms for $w-P_a$ are at most $512(16+128)D=73728D$. See [NormalizedGroupSq](../../../lean/lean-4.34.1/Response/Regular/NormalizedGroupSq.lean), [NormalizedSquares](../../../lean/lean-4.34.1/Response/Regular/NormalizedSquares.lean) and [ReferenceProfile](../../../lean/lean-4.34.1/Response/Regular/ReferenceProfile.lean).

The raw gauge has squared Hellinger distance at most $e_a$ from $y$, by the capped distance inequality divided by the row mass. Replaced rows give zero distance. The normalization lemma gives $\sum_x(\sqrt{g_x}-\sqrt{w_x})^2\le64e_a$ in [RawHellinger](../../../lean/lean-4.34.1/Response/Regular/RawHellinger.lean). Grouping bins contracts this distance. The hard lines of $w$ have mass at most $64/k$ and those of $g$ at most $U$ by the test cap. Hence each of the three hard-bin squared norms for $g-w$ is at most $256Ue_a$, using $(\sqrt{g_i}+\sqrt{w_i})^2\le4U$. The full cell bound instead uses the unit cap. [RestrictedSquares](../../../lean/lean-4.34.1/Response/Regular/RestrictedSquares.lean) and [HardProfile](../../../lean/lean-4.34.1/Response/Regular/HardProfile.lean) add the two discrepancies, and [ScaleProfile](../../../lean/lean-4.34.1/Response/Regular/ScaleProfile.lean) and [ShiftProfile](../../../lean/lean-4.34.1/Response/Regular/ShiftProfile.lean) yield the asserted bounds.

## Substitution in the regular-row sum

Let $Z_a=V_a+V_{a_L}+V_{a_R}+k^{-1/2}V_{(*,*)}$. In [REGULAR-ROW](REGULAR-ROW.md) take $y=1/k$ for the subset weight and write
$$
 N=150000 q(1+1/k)^{2k}U/k .
$$
Then [ProfileMoments](../../../lean/lean-4.34.1/Response/Regular/ProfileMoments.lean) and [MaskMoments](../../../lean/lean-4.34.1/Response/Regular/MaskMoments.lean) give
$$
 A\le(8+2q)NV_a^2,\qquad B\le(32+4608q)NZ_a^2.
$$
For each mask $m$, $V_{a_m}^2/k\le Z_a^2$. Thus the extra power $1/k$ in the cell bound absorbs the double mask. [ProfileVariation](../../../lean/lean-4.34.1/Response/Regular/ProfileVariation.lean) also bounds the squared total variation term there by $153600000 k^3 Z_a^2$ using Cauchy–Schwarz over at most $4k^2$ cells and the four masks.

[regular_energy](../../../lean/lean-4.34.1/Response/Regular/RegularEnergy.lean) combines all these finite inequalities. This estimate is suited to rows with at least one wildcard. On a hard-hard centre the displayed $A$ term needs refinement, since the empty selection has zero derivative and the one-letter selection needs a mixed estimate. Verification of the input conditions, asymptotic substitutions and exceptional rows also remain.
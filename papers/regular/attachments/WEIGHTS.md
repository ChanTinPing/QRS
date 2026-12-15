# All centre weights from deterministic retention

For every coupling of the paired stars and every label $a$,
$$
 (1-2k/d)r_a^0\le r_a .
$$
In each word, a changed output requires an input colour occurring exactly once. This maps the changed sites injectively into the $k$ colours, so at most $2k$ sites of the two words together can change. At every other site the output equals the centre pair. This argument also works for the mixed labels and the double wildcard. [centre_below_port](../../../lean/lean-4.34.1/Response/Regular/WeightedRows.lean) proves the consequence $r^0_a\le2r_a$ when $d\ge4k$.

Use $h_a=0$ if $r_a=0$. This convention changes no contribution with positive actual centre weight, and the row error $e_a$ at a zero row is at least the error with normalized $W_a$, since $W_a$ has mass $1+O(1/m)$. Alternatively all the inequalities below work for either choice because they use only $r_a e_a$ and $0\le e_a\le3$. [RowError](../../../lean/lean-4.34.1/Response/Regular/RowError.lean) checks $e_a\le3$ from nonnegativity and the kernel ceiling of two, and $\sum_a r_a e_a=E$ exactly.

The elementary inequality $\mu\le2s+2(\sqrt s-\sqrt\mu)^2$ and the scalar entropy comparison give
$$
 \mu_a^0\le2r_a^0+2\operatorname{cost}(r_a^0,\mu_a^0).
$$
Consequently,
$$
 \sum_a r^0_a e_a\le2E,\qquad
 \sum_a(\mu^0_a+r^0_a)e_a\le6E+6D_0 .
$$
These are the weighted error inputs of ER V (22) in the homogeneous case. They remove a separate small-cell argument and any additive correction in the first estimate. [CentreEnergy](../../../lean/lean-4.34.1/Response/Regular/CentreEnergy.lean) proves the finite inequalities. [uniform_centre_energy](../../../lean/lean-4.34.1/Response/Regular/CentreBounds.lean) verifies all the hypotheses for any coupling of the valid planted stars, without an entropy sign or symmetry assumption.
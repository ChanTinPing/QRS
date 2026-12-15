# Hard centres and the uniform endpoint estimate

For a hard-hard centre the estimate of [ROW-ENERGY](ROW-ENERGY.md) can be sharpened. Here each selected colour is pinnable. Thus $c=r=|I|+|J|$ and a nonempty selection carries at least one extra power of $\rho$.

In [GradedHard](../../../lean/lean-4.34.1/Response/Regular/GradedHard.lean) we check that the empty selection contributes zero. Indeed $E=|\sum_x v_a(x)|=0$ by normalization, and $0\le D\le E$ by [NoHardPin](../../../lean/lean-4.34.1/Response/Regular/NoHardPin.lean). If $r=1$ use the mixed bound of [ONE-PIN](ONE-PIN.md) directly. For $r\ge2$ use $\rho^r D^2\le\rho^2D^2$. Thus [ShortHardMark](../../../lean/lean-4.34.1/Response/Regular/ShortHardMark.lean) bounds each small selection by
$$
 e^2d^2 y^r(2\rho ED+\rho^2D^2).
$$

Substitute the two signed prices of [SIGNED](SIGNED.md), enlarge to both full powersets and retain the cutoff $r\le q$ in [ShortHardSum](../../../lean/lean-4.34.1/Response/Regular/ShortHardSum.lean). At $y=1/k$, put
$$
 L=10000(1+q)N,\qquad
 W_a=V_a+V_{a_L}+V_{a_R}+k^{-1/2}V_{(*,*)},
$$
where $N$ is defined in [ROW-ENERGY](ROW-ENERGY.md). [BothMoments](../../../lean/lean-4.34.1/Response/Regular/BothMoments.lean) bounds the two weighted squared prices by $L V_a^2$ and $L W_a^2$. Applying [Cauchy–Schwarz](../../../lean/lean-4.34.1/Response/Regular/ShortCross.lean) with the same weight and cutoff bounds the mixed product by $LV_aW_a$.

Consequently [HardShortEnergy](../../../lean/lean-4.34.1/Response/Regular/HardShortEnergy.lean) and [HardEnergy](../../../lean/lean-4.34.1/Response/Regular/HardEnergy.lean) bound the entire sum of refined costs by
$$
 e^2d^2\left[
 L(2\rho V_a W_a+\rho^2 W_a^2)
 +\frac{307200000 k^3 W_a^2}{u^n}\exp\{ku(1+2Me)^2 e^{-db}\}
 \right].
$$

## Uniform quantifiers

[uniform_regular_rows](../../../lean/lean-4.34.1/Response/Regular/UniformRegularRows.lean) combines this hard-hard estimate and the wildcard estimate of [regular_energy](../../../lean/lean-4.34.1/Response/Regular/RegularEnergy.lean). For every fixed window constant and tilt $0<t\le1/2$, for all sufficiently large $k$, the conclusion holds for every allowed degree, fixed point, coupling with the reference marginals and symmetric empirical table, and every centre of positive empirical probability. There exists an interpolation point $0<z<1$ for the row **before** choosing the marginal floor, cell cap, tail and cutoff parameters. If the interpolated row meets those finite regularity conditions, $\log G_a(1)-G'_a(0)$ is bounded by the appropriate expression times $256k^{2s}$, with $s$ the number of wildcards.

In particular the extra mixed term now has the expected power of $\rho$. This completes the finite sums in the regular case. The asymptotic parameter substitutions, the input regularity analysis and the exceptional rows remain to be verified for (Q).
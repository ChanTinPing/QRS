# Verifying the input conditions at hard centres

The estimate [uniform_regular_rows](HARD-ENERGY.md) applies if the unmarked interpolation law has sufficiently large eligible hard marginals and sufficiently small joint cells. [uniform_hard_rows](../../../lean/lean-4.34.1/Response/Regular/UniformHardRows.lean) verifies a uniform split for every hard-hard centre $a$ whenever the hard centre masses are at most $\eta/(k-1)$ with $\eta\le10^{-13}$. This smaller choice of the fixed overlap cutoff is sufficient for the estimate here. It imposes no extra restriction on $t$.

* If $e_a\le10^{-20}/k$, every point of the closed interpolation segment satisfies the regular input conditions with $b=(1-10^{-6})/k$ and $h=10^{-9}/k$.
* At any value of $e_a$, at most $128000 k e_a$ eligible hard marginals in the two coordinates of $g_a$ combined are below $0.9/k$.

The constants are deliberately loose. The finite proof [HardInputRows](../../../lean/lean-4.34.1/Response/Regular/HardInputRows.lean) uses $k\ge10^{15}$ along with the fixed-point and test estimates. The full theorem has no asserted effective starting value.

## Reference distributions

A hard-hard port output determines the corresponding hard-hard centre. Averaging over slots therefore gives $r_{ij}\le r^0_{ij}$ for hard $i,j$, by [HardOutSmall](../../../lean/lean-4.34.1/Response/Regular/HardOutSmall.lean). The hard cells of both $r$ and $\mu$ are at most $10^{-12}/k$, the second estimate using the product form. The one-coordinate hard marginals of both tables are at least $(1-10^{-9})/k$, by [NearOneKernel](../../../lean/lean-4.34.1/Response/Regular/NearOneKernel.lean) and [DiffuseActual](../../../lean/lean-4.34.1/Response/Regular/DiffuseActual.lean).

For either table $s$ let $y_x=J_{ax}s_x$. On an eligible hard line, only the opposite centre colour is forbidden. Every other kernel entry is at least $1-10^{-9}$. Thus
$$
 \sum_j y_{ij}\ge(1-10^{-9})[(1-10^{-9})-10^{-12}]/k.
$$
The total mass is at most $1+10^{-9}$ and at least $1/16$. Hence both normalized reference laws have eligible marginals at least $(1-10^{-7})/k$ and eligible joint cells at most $10^{-10}/k$. See [DiffuseStrip](../../../lean/lean-4.34.1/Response/Regular/DiffuseStrip.lean) and [DiffuseInput](../../../lean/lean-4.34.1/Response/Regular/DiffuseInput.lean).

## Perturbation

Use the squared Hellinger bound $64 e_a$ from [ROW-ENERGY](ROW-ENERGY.md) for the true row $g$ and normalized empirical reference $w$. For a bin with observed and reference masses $x,y$ and $\delta=(\sqrt{x}-\sqrt{y})^2$,
$$
 x\ge(1-\tau)y-\delta/\tau,\qquad x\le 2y+2\delta .
$$
[InputFloor](../../../lean/lean-4.34.1/Response/Regular/InputFloor.lean) and [RegularTransfer](../../../lean/lean-4.34.1/Response/Regular/RegularTransfer.lean) use $\tau=10^{-7}$ and the assumed small $e_a$ to get the relaxed thresholds at $g$. They hold on the whole segment by [RegularSegment](../../../lean/lean-4.34.1/Response/Regular/RegularSegment.lean).

For the second assertion, use $\tau=1/20$. Each marginal below $0.9/k$ costs at least $1/(1000k)$ in the projected Hellinger sum. Each projection contracts that sum, so adding the counts for the two coordinates gives the stated bound. See [ScarceBound](../../../lean/lean-4.34.1/Response/Regular/ScarceBound.lean).

This verifies the small-error hard case and the count needed for large errors. The endpoint estimate for exceptional rows, the corresponding wildcard analysis and the scalar asymptotic substitutions remain.
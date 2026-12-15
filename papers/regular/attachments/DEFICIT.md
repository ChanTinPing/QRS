# Direct logarithm bound for hard centres

The regular-row Taylor estimate applies to all small-error hard centres by [HARD-INPUT](HARD-INPUT.md). For the remaining hard centres one needs a bound on the endpoint logarithm itself. [uniform_hard_log](../../../lean/lean-4.34.1/Response/Regular/UniformHardLog.lean) gives, throughout the fixed-point window at fixed tilt $0<t\le1/2$ under the hard centre cutoff $\eta\le10^{-13}$, for every supported hard-hard centre $a$,
$$
 \log G_a(1)
 \le \log 1024+128000 k e_a\log(1+2Me)
     +k(1+2Me)^2\exp(-0.9d/k).
$$
Here $d$ is the slot count, $M$ the same discount as in [SELECTED](SELECTED.md), $e$ Euler's number, and $e_a$ the row error. There is no lower bound on $e_a$ in the checked estimate.

## No marked slots

Apply the exact paired expansion to the endpoint itself. The same discount on placements used for the derivative gives the bound $M^r$ times a product of one-slot charges. The logarithmic estimate for each charge is the active mass divided by $M$, minus the excluded mass. Summing the first part over the slots costs at most $r$. Thus [EndpointBlock](../../../lean/lean-4.34.1/Response/Regular/EndpointBlock.lean) and [EndpointSets](../../../lean/lean-4.34.1/Response/Regular/EndpointSets.lean) give
$$
 G_a(1)\le512\sum_{I,J}(2Me)^r\exp(-d(1-U(I,J))).
$$
There is no extra power of $k$ because neither coordinate is a wildcard. [ScaleData](../../../lean/lean-4.34.1/Response/Regular/ScaleData.lean) and [EndpointInputs](../../../lean/lean-4.34.1/Response/Regular/EndpointInputs.lean) check the numerical scale and activation inequalities for the actual test.

## Deficient letters

Let $B,C$ consist of the eligible letters of mass below $0.9/k$ in the first and second coordinates. Split $I$ into $I\setminus B,I\cap B$ and likewise $J$ with $C$. Removing the deficient letters can only increase avoidance. The geometric weights on the removed subsets sum to $(1+2Me)^{|B|+|C|}$. The same step works for any nonnegative antitone set weight by [OmitSubsets](../../../lean/lean-4.34.1/Response/Regular/OmitSubsets.lean) and [BadSubsetPair](../../../lean/lean-4.34.1/Response/Regular/BadSubsetPair.lean).

For the remaining letters use [exponential avoidance](AVOIDANCE.md) at zero cutoff and unit auxiliary weight. [DefectiveAvoidance](../../../lean/lean-4.34.1/Response/Regular/DefectiveAvoidance.lean) and [ScarceAvoidance](../../../lean/lean-4.34.1/Response/Regular/ScarceAvoidance.lean) bound the remaining sum by $2\exp(k(1+2Me)^2\exp(-0.9d/k))$. Taking logs and inserting the deficient-letter count gives the formula in [HardEndpointLog](../../../lean/lean-4.34.1/Response/Regular/HardEndpointLog.lean).

The asymptotic application needs $\log(1+2Me)=o(\log k)$, control of the first derivative, and the large-error hypothesis $k e_a>10^{-20}$. The smaller rows instead use the mixed derivative bound.
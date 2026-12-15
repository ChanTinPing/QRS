# Verifying the endpoint inputs at wildcard sources

Choose the fixed tilt $0<t\le 10^{-20}$ and hard overlap cutoff $\eta\le 10^{-22}$. Denote the actual output law by $r$ and the compatible tensor kernel by $J$. Let $m$ be the raw test row before division by its row sum. We check [both endpoint hypotheses](WILD-ENDPOINT.md) and locate the only possible cause of irregularity.

## Normalization

At any wildcard source $a$ and hard-hard target $b$, the ordinary gauge gives
$$
 (1-t)J_{ab}r_b\le m_b\le(1+t)J_{ab}r_b .
$$
The tiny-row replacement satisfies the same bounds. For large $k$, the kernel is bounded by $1+10^{-20}$ everywhere and below by $1-10^{-20}$ on compatible pairs. On the set $S$ of targets containing a wildcard, apply the restricted correction bound with $\varepsilon=10^{-20}$. This is possible since $4/k\le \varepsilon\,\mathrm{softCut}(k)$. The sum of $J_{ab}r_b$ on $S$ is bounded by $(1+10^{-20})8/k$. Thus the sum of the absolute corrections on $S$ is at most
$$
  3\sqrt{(1+10^{-20})8/k}\sqrt{e_a}+2\varepsilon e_a,
$$
where $e_a\le3$. Together with the lower bound from the hard targets this gives
$$
  1/16\le\sum_bm_b\le 1+10^{-18}.
$$
For the normalized law $g$ it follows that $(1-10^{-17})r_b\le g_b\le128r_b$ whenever both coordinates of $b$ are hard and compatible.

## Retaining the hard targets

Every hard-hard output comes from the identical hard-hard centre, hence $r_{ij}\le\eta/(k-1)\le10^{-21}/k$ for hard $i,j$. The marginal mass of each hard letter is at least $(1-10^{-20})/k$. For a required first letter $i$, retain the hard targets with second letter compatible with $a_2$. We lose $r_{i*}$ and at most one hard cell. This proves
$$
  g_1(i)\ge (1-10^{-16})/k-r_{i*},\qquad
  g_2(j)\ge (1-10^{-16})/k-r_{*j},\qquad
  g_{ij}\le10^{-18}/k
$$
on the required letters. Each loss profile sums to at most $(1/2+10^{-16})/k$ by the fixed-point limit for the port wildcard probability. This verifies **WildInputs**. The independent reference has the same estimates with all mixed losses bounded by $4/k^2$.

If all mixed cells $r_{i*}, r_{*j}$ with hard $i,j$ are at most $10^{-7}/k$, both endpoints are regular, hence so is the segment. Independently of the mixed cells, the [logarithmic bound](WILD-ENDPOINT.md) holds. [uniform_wild_rows](../../../lean/lean-4.34.1/Response/Regular/UniformWildRows.lean) combines both statements. What remains for (Q) is to pay for the logarithm from the centre entropy if one mixed cell exceeds the threshold.
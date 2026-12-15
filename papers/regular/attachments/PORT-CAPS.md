# Frequency control for the capped test

Throughout the [fixed-point window](COMPARISON.md), every admissible word coupling satisfies
$$
 H_{ab}\le 8/k^2 .
$$
For a **hard** source label $a$ of mass $r_a\ge k^{-40}$, both one-copy input marginals of the conditional row $h_a$ are bounded by $129/k$, including on wildcard letters. Thus both conclusions hold on the range used by the capped proof, whose replacement threshold $(k-1)^{-40}$ is larger. Neither conclusion requires reversal symmetry or entropy feasibility. See [uniform_caps](../../../lean/lean-4.34.1/Response/Regular/PortCaps.lean).

The joint cell bound follows by projecting onto just one copy of the uniform port. Its input-output cell has mass at most $(2/k)^2/q$ by the one-site formula, with $q\ge 1/2$. This is the bound needed to preserve the product when capping opposite soft entries. See [PortCell](../../../lean/lean-4.34.1/Response/Regular/PortCell.lean).

For a fixed input letter let $N$ be its occurrence count in one word, $A$ the number of sites giving output pair $a$ and $B$ the number of those sites where the chosen copy also carries the specified letter. On hard rows we have
$$
 B\le \frac{128}k A + \frac{d}{k^{64}} e^N .
$$
Indeed, if $N>64\log k$ the second term exceeds $d$. Otherwise $B=0$ unless the centre label equals $a$. In that case $A\ge d-2k\ge d/2$, because each changed site in a given copy uses a distinct singleton colour. Since $d\ge k\log k$ the first term covers all $N$ occurrences. This is the reason for restricting this argument to hard rows. See [HardOrigin](../../../lean/lean-4.34.1/Response/Regular/HardOrigin.lean) and [InputHits](../../../lean/lean-4.34.1/Response/Regular/InputHits.lean).

If a letter has probability $w\le2/k$ before conditioning, then
$$
 \mathbb E_\pi e^N \le (1+w(e-1))^d/Z_d
 \le e^{2dw}/Z_d \le k^{23}
$$
for large $k$, using $d\le3k\log k$ and $Z_d\ge1/(2k)$. This holds under the coupling by its prescribed one-copy marginals. Divide the averaged bound for $B$ by $d$. The additive term $k^{-41}$ is at most $r_a/k$, giving the stated constant. The proof uses neither independence of the two words nor independence between the selected output and the input count. See [HitMoment](../../../lean/lean-4.34.1/Response/Regular/HitMoment.lean), [WeightedHits](../../../lean/lean-4.34.1/Response/Regular/WeightedHits.lean) and [HardInput](../../../lean/lean-4.34.1/Response/Regular/HardInput.lean).
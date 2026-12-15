# A bound indexed only by selected colour sets

[uniform_selected](../../../lean/lean-4.34.1/Response/Regular/UniformSelected.lean) combines the [actual star expansion](STAR-EXPANSION.md) and the [shared-placement bound](SLOT-CHARGES.md). It has no assumption on the size of the empirical coupling beyond its nonnegativity, its specified marginals and port symmetry. It controls the Taylor remainder by a sum over two subsets of colours. Quantitative bounds on this sum for regular rows and a separate estimate for irregular rows are still necessary.

## A uniform marginal bound

Write $d=n+1$, $k$ for the number of hard colours and $P=\log^{10}(k-1)/(k-1)$. The normalized row of the test is $g_a(b)=J_{ab}\mu_bT_{ab}$. We first verify that every hard input letter in either coordinate has probability at most $160P/t$ under every $g_a$.

For the raw row $m$ set $y_b=J_{ab}r_b$. On a replaced row $m=y$. On an unreplaced hard row the gauge gives
$$
 \sum m\ge t/2,\qquad m_b\le H_{ab}/r_a+y_b.
$$
For any hard input letter the first term has marginal at most $129/k$ by the [empirical frequency estimate](../../../lean/lean-4.34.1/Response/Regular/HardInput.lean). The second has marginal at most $4/k$. On a soft row $m_b\ge y_b/2$ for hard input pairs and $m_b\le 2y_b+P\mathbf1_{\{b\text{ soft}\}}$ for all $b$. When one input is fixed and hard there is only one possible soft input pair on that line. Thus the raw row has marginal at most $10P$ in all cases. For soft and replaced rows, excluding four coordinate lines bounds the total mass below by $1/16$. The normalized bound follows from the common floor $t/16$. See [RawProfile](../../../lean/lean-4.34.1/Response/Regular/RawProfile.lean), [RawHardLine](../../../lean/lean-4.34.1/Response/Regular/RawHardLine.lean), [FullNormalizer](../../../lean/lean-4.34.1/Response/Regular/FullNormalizer.lean) and [TestCaps](../../../lean/lean-4.34.1/Response/Regular/TestCaps.lean).

For prescribed switch flags the slot weight at $0\le z\le1$ is the convex interpolation between $P_a(b)=J_{ab}\mu_b$ and $P_a(b)T_{a',b}$, with $a'$ the masked centre. By [MaskedBase](../../../lean/lean-4.34.1/Response/Regular/MaskedBase.lean), $P_a(b)\le4P_{a'}(b)$. A hard letter therefore has mass at most
$$
 K=4/k+4(160P/t)
$$
for any flags. Summing the four flag values bounds every absolute Boolean difference. A union bound on the $r=|I|+|J|$ selected colours bounds the active mass by $4Kr$ per slot. Thus the placement lemma applies with $M=1+4dK$, of order $O_t(\log^{11} k)$ in the window. See [ActiveBound](../../../lean/lean-4.34.1/Response/Regular/ActiveBound.lean), [PinActivity](../../../lean/lean-4.34.1/Response/Regular/PinActivity.lean) and [DiscountedStar](../../../lean/lean-4.34.1/Response/Regular/DiscountedStar.lean).

## The remaining sum

Hard coordinates select arbitrary subsets of the other hard colours. Wildcard coordinates select subsets of at least two hard colours. The absolute coefficient of every code pair is at most $2^r$ by [CoversCodes](../../../lean/lean-4.34.1/Response/Regular/CoversCodes.lean). [SelectionSum](../../../lean/lean-4.34.1/Response/Regular/SelectionSum.lean) and [StarSetCost](../../../lean/lean-4.34.1/Response/Regular/StarSetCost.lean) group the expansion by $I,J$.

Write $U=U_a(I,J;z)$ for the unmarked avoidance mass at interpolation parameter $z$. Write $D=D_a(I,J;M)$ for the discounted derivative charge of one slot as defined in [SLOT-CHARGES](SLOT-CHARGES.md). Then, with $s(a)$ wildcard coordinates, some $z\in(0,1)$ satisfies
$$
 \log G_a(1)-G'_a(0)
 \le 256 k^{2s(a)}
 \sum_{I,J}(2M)^r \exp(2+r-d(1-U)) (dD)^2.
$$
[SelectedBounds](../../../lean/lean-4.34.1/Response/Regular/SelectedBounds.lean) checks the concrete test and all support conditions before transferring the estimate to the whole window. The right side contains no sum over assignments of colours to slots.
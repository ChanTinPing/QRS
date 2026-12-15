# Summing over shared singleton placements

The following estimate for [the paired slot expansion](SLOT-EXPANSION.md) removes a placement-counting step in [ER VI](../../er/attachments/ER-PINS.md) §2. It works with heterogeneous slot laws. The regular graph application uses identical slot tests. It includes no estimate of the sum over the two selected colour sets.

## The local sums

Fix selected colour sets $I,J$ and write $r=|I|+|J|$. A selected colour is absent or has exactly one designated occurrence. The input $b$ has projections $\pi b,\sigma b$. Its local data are
$$
 t(b)=(I\cap\{\pi b\},J\cap\{\sigma b\}),\qquad
 n(t)=|t_1|+|t_2|.
$$
A prescribed pair of codes determines a sequence $t_i$ of the sets pinned at each slot. Compatibility at $i$ means $t_i=t(b)$. This includes impossible multiple pins on the same side, for which no letter is compatible. Fixing $I,J$, the sequence determines the two codes and $\sum_i n(t_i)\le r$. See [PinView](../../../lean/lean-4.34.1/Response/Regular/PinView.lean), [HardView](../../../lean/lean-4.34.1/Response/Regular/HardView.lean) and [PairedSlots](../../../lean/lean-4.34.1/Response/Regular/PairedSlots.lean).

For a slot test $w_i(b,s,t)$ write $L_i(w_i;u)$ for the sum over inputs with local data $u$, taking the appropriate Boolean difference on the pinned sides as in the expansion. In particular the empty datum uses the original value at flags $(0,0)$. For $M\ge1$ set
$$
 D_i(w_i)=\sum_u M^{-n(u)} |L_i(w_i;u)|.
$$
The absolute value is outside the sum over inputs, so signed marginal cancellations survive. A product over a compatible sequence is at most $M^r$ times its discounted product. Dropping the global restrictions on the sequence now gives
$$
 \sum_{\text{codes over }I,J}\prod_i |L_i(w_i;t_i)|
 \le M^r\prod_i D_i(w_i).
$$
[discounted_embeddings](../../../lean/lean-4.34.1/Response/Regular/DiscountedEmbeddings.lean) and [discounted_site_sum](../../../lean/lean-4.34.1/Response/Regular/DiscountedSite.lean) prove this bound. It requires no enumeration of the ways a slot can be shared.

## Two derivatives

Take $w_i=f_i+z g_i$. Write $U_i=|L_i(w_i;(\varnothing,\varnothing))|$ and $P_i$ for the sum of the absolute Boolean differences over the inputs hitting at least one selected colour, now taking absolute values separately per input. By [unmarked_charge](../../../lean/lean-4.34.1/Response/Regular/UnmarkedCharge.lean),
$$
 D_i(w_i)\le U_i+P_i/M.
$$
Assume $\sum_i P_i\le rM$. For example this follows when each selected letter has aggregate mass at most $M$ over all slots under an envelope for the absolute differences. Thus an upper bound on the averaged marginals is enough. A bound at every slot is unnecessary.

Differentiate the product twice, mark the ordered pair of distinct slots $i,j$ and use the discounted inequality with $g_i,g_j$ at these slots. The remaining product of local sums is at most
$$
 \exp\left(2+r-\sum_l(1-U_l)\right)
$$
because $1+x\le e^x$ and both omitted exponents $U_l-1+P_l/M$ are at least $-1$. Sum the bounds over the marked pair. This proves
$$
 \sum_{\text{codes over }I,J}\left|
 \frac{d^2}{dz^2}\prod_i L_i(f_i+z g_i;t_i)\right|
 \le M^r\exp\left(2+r-\sum_i(1-U_i)\right)
                 \left(\sum_i D_i(g_i)\right)^2 .
$$
See [TwiceProduct](../../../lean/lean-4.34.1/Response/Regular/TwiceProduct.lean), [DiscountedTwice](../../../lean/lean-4.34.1/Response/Regular/DiscountedTwice.lean), [TwoCharge](../../../lean/lean-4.34.1/Response/Regular/TwoCharge.lean) and [charged_block](../../../lean/lean-4.34.1/Response/Regular/ChargedBlock.lean). The outer inclusion-exclusion coefficients and the normalization of the conditioned star are separate. For (Q) the remaining tasks include bounds for the derivative charges, the exclusion exponent and the selected-set sum, as well as the treatment of exceptional rows.
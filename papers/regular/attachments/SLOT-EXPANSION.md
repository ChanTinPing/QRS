# A finite expansion by colour and slot

This note supplies finite identities for the regular case of [ER VI](../../er/attachments/ER-PINS.md) §1. The identities also allow different weights at every slot. They do not establish the estimates on the absolute sum in ER VI §§2 or 4.

## Codes for the hard coordinate

Take any finite alphabet, any finite set of slots, a set $R$ of required colours and a set $U$ of colours allowed to cause a singleton switch. The condition on the centre colour itself can be imposed by giving weight zero to forbidden input letters. A hard parent letter may remove one colour from $R$ and $U$ independently.

For each colour $c$, choose exactly one of the following codes.

* A free colour imposes no restriction and has coefficient one.
* A missing colour must belong to $R$. Its coefficient is $-1$ and it is forbidden in every slot.
* A pinned colour must belong to $U$. Its coefficient is one and it must occur exactly once, in its designated slot.

Let $x$ be a word. At a slot $i$ let $f_i(0),f_i(1)$ denote the two weights, with $1$ denoting a switch. Use $f_i(0)$ if the slot has no pin and $f_i(1)-f_i(0)$ if it has a pin. Sum the products over compatible codes, including their coefficients. The result equals the original product with the exact singleton switches, multiplied by the indicator that every required colour occurs.

Indeed group the slots by the colour they contain. For each missing required colour the free and missing codes cancel. For each eligible singleton the free and pinned terms add to $f_i(1)$. Other occupied colours have only the free term. This proves [single_colour_pins](../../../lean/lean-4.34.1/Response/Regular/SingleColourPins.lean) and [all_colours_pins](../../../lean/lean-4.34.1/Response/Regular/AllColourPins.lean). A selected colour with designated slot $j$ satisfies at each $i$ the local condition
$$
  x_i=c \quad\Longleftrightarrow\quad i=j.
$$
For an absent colour the right side is always false. Hence the constraints are a product over slots by [pin_slots_factor](../../../lean/lean-4.34.1/Response/Regular/PinSlots.lean). This arrangement enforces distinct pins within a coordinate without a separate injection condition.

## Soft coordinate and pairs

For a soft coordinate with set $S$ of eligible missing colours, use a subset $T\subseteq S$ of excluded colours, no pins and coefficient
$$
 (-1)^{|T|}(|T|-1)+\mathbf1_{\{T=\varnothing\}} .
$$
[TwoMissInversion](../../../lean/lean-4.34.1/Response/Regular/TwoMissInversion.lean) sums this to the indicator of at least two missing colours by splitting on membership of one distinguished colour. The empty and singleton sets have coefficient zero.

[PinRule](../../../lean/lean-4.34.1/Response/Regular/PinRule.lean) provides both rules. [paired_pin_expansion](../../../lean/lean-4.34.1/Response/Regular/PairedPinExpansion.lean) applies them successively to two projections of any input alphabet. Each position has weight $f_i(b,s,t)$ with two switch flags $s,t$. An unpinned slot uses $f_i(b,0,0)$. A pin in one coordinate gives the corresponding first difference. A shared pin gives the mixed difference
$$
 f_i(b,1,1)-f_i(b,1,0)-f_i(b,0,1)+f_i(b,0,0).
$$
The sum over all words now factors into a product of sums over the single-slot input $b$. No independence of the two projections of $b$ is assumed.

## One parameter for the entire remainder

For an affine interpolation $f_i+z g_i$, let $A_i(u,v)$ and $B_i(u,v)$ denote these slot sums applied separately to $f_i$ and $g_i$. If $w_u,w_v$ are the code coefficients and $q$ is an outside multiplier, the [affine expansion](../../../lean/lean-4.34.1/Response/Regular/AffinePins.lean) reads
$$
 F(z)=q\sum_{u,v} w_u w_v\prod_i(A_i+zB_i).
$$
A switch-independent $f_i$ gives $A_i=0$ at every pinned position. For the whole expression there is one $z\in(0,1)$ such that
$$
 2(F(1)-F(0)-F'(0))=
 q\sum_{u,v}w_uw_v\sum_{i\ne j}B_i B_j\prod_{h\ne i,j}(A_h+z B_h).
$$
Subtract the quadratic with the same value and first derivative at zero and the same value at one. Rolle's theorem twice yields the identity. [SecondRemainder](../../../lean/lean-4.34.1/Response/Regular/SecondRemainder.lean) and [PinRemainder](../../../lean/lean-4.34.1/Response/Regular/PinRemainder.lean) prove it in Lean. The two differentiated positions need no case split according to the number of pins. All retained unpinned factors use the same interpolation parameter, even with heterogeneous slot weights.
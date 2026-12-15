# Exponential avoidance for the actual selected-set bound

Keep the notation of [SELECTED](SELECTED.md), with $d$ slots (Lean uses $d+1$). For the unmarked row $f=(1-z)P_a+zg_a$ write
$$
 U(I,J)=\sum_{x_1\notin I,\ x_2\notin J} f_x .
$$
[BareLaw](../../../lean/lean-4.34.1/Response/Regular/BareLaw.lean) verifies positivity in the weak sense and normalization given the test normalization. Suppose each eligible hard letter in each coordinate has mass at least $b$ under $f$. Write
$$
 L=4\sum_{j\in\{0,1\}^2}\sum_x|g_{\mathrm{mask}(a,j)}(x)-P_{\mathrm{mask}(a,j)}(x)|.
$$
By the triangle inequality on the fibers of the stamp map and $M\ge1$, the discounted charge $D$ is bounded by the total variation norm of the signed mixed difference. Summing the four flag values and applying the ratio bound for masked base weights proves $D\le L$ in [GradientCrude](../../../lean/lean-4.34.1/Response/Regular/GradientCrude.lean). This estimate is used only for large sets.

## Large sets

For any $u\ge1$ and integer $n\ge0$, [set_tail](../../../lean/lean-4.34.1/Response/Regular/SetTail.lean) gives
$$
 u^n \sum_{I,J:\ r\ge 2n}(2M)^r\exp(2+r-d(1-U))(dD)^2
 \le 2 e^2(dL)^2 \exp\{ku(1+2Me)^2 e^{-db}\}.
$$
The sum uses exactly the admissible sets in the star expansion. There is no restriction on the joint cells. The argument passes to the full powersets of the eligible letters after bounding the gradient in [SetTailPoint](../../../lean/lean-4.34.1/Response/Regular/SetTailPoint.lean).

Here is a finite way of handling the exponential weight. Independently for each joint letter $x$ set a bit to zero with probability $\exp(-df_x)$. The event that all bits hitting $I$ or $J$ are zero has probability exactly $\exp(-d(1-U))$, by [Void](../../../lean/lean-4.34.1/Response/Regular/Void.lean) and [BitPair](../../../lean/lean-4.34.1/Response/Regular/BitPair.lean). For any subset of $j$ eligible letters in one projection the corresponding probability is at most $\exp(-db)^j$. Let $X,Y$ denote the sizes of the two sets missed by the nonzero bits. Conditional on the bits, the weighted count of missed subset pairs with $r\ge 2n$, each weighted by $A^r$, is at most
$$
 \mathbf 1_{X+Y\ge2n}(1+A)^{X+Y}.
$$
Multiplication by $u^n$ bounds this by $[u(1+A)^2]^X+[u(1+A)^2]^Y$. Taking expectations by the subset expansion in [Missing](../../../lean/lean-4.34.1/Response/Regular/Missing.lean) proves [exp_pin_tail](../../../lean/lean-4.34.1/Response/Regular/ExpPinTail.lean). The bits in different coordinates need no independence.

## Small sets

If all joint cells on $I\times J$ have mass at most $h$, then [TwoMass](../../../lean/lean-4.34.1/Response/Regular/TwoMass.lean) gives $1-U\ge rb-|I||J|h$. Thus for $r\le4W$, [SmallAvoid](../../../lean/lean-4.34.1/Response/Regular/SmallAvoid.lean) gives
$$
 \exp(-d(1-U))\le\exp(-d(b-Wh))^r .
$$

For example, with $b\ge0.999999/k$, $h\le2\cdot10^{-9}/k$, $d=2k\log k+O(\log k)$ and $M=O(\log^{11}k)$, the choices $n=64$, $u=k^{3/4}$ and $W=32$ give a tail of order $O(k^{-48}(dL)^2)$ and a small-set exponential factor at most $k^{-1.99999r}$ for large $k$. These asymptotic substitutions are explanatory. The checked bounds retain their finite parameters. Application still requires relating row variations to the energy, obtaining the hypotheses for the regular rows, the signed small-set estimates, and control of exceptional rows.
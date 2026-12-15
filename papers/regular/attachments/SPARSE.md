# A finite entropy transfer for sparse changes

This gives the comparison underlying [Warning II, §2](WARNING-LOW.md), including the double-wildcard case. It avoids clipping the sample space at a likelihood threshold. Let
$\phi(x,y)=x\log(x/y)-x+y$ for $x\ge0,y>0$, taking $0\log0=0$.

## Pointwise controls

For $L\ge2$ both inequalities hold:
$$
 (x-y)^2\le (2x+2y)\phi(x,y),\qquad
 (x-y)^2\le (2x/L+4e^L y)\phi(x,y).
$$
The first follows by factoring through square roots and using the [Hellinger bound](HARD-BLOCK.md). The same proof gives the second for $x\le e^L y$. Otherwise $\phi(x,y)\ge Lx/2$ and $(x-y)^2\le x^2$.

Suppose $w\ge0$ and $y/2\le z\le2y$. Then
$$
 \phi(x,y)\le272\phi(w,z)+4[(x-y)-(w-z)]^2/y.
$$
Indeed $\phi(x,y)y\le(x-y)^2$ by the logarithm tangent bound. Unless the quadratic term already suffices, $|x-y|\le2|w-z|$ and $x-y\le 2w$. For $w\le16z$ use $(w-z)^2\le2(w+z)\phi(w,z)$ to obtain the stated constant. For $w>16z$, $\log(w/z)\ge2$, hence $\phi(w,z)\ge w$ and $w\log(w/z)\le2\phi(w,z)$. If $x\le y$ the assertion now follows from $\phi(x,y)\le y$. Otherwise $x\le3w$, $x/y\le (w/z)^2$ and $\phi(x,y)\le x\log(x/y)\le12\phi(w,z)$.

## Sparse transfer

Let $p,q$ be actual and reference star-pair laws. Given functions $F_b(\omega)$, suppose each sample has at most $h$ nonzero entries. Use weights $W_b(\omega)$ satisfying
$$
 (p-q)^2\le W_b\phi(p,q),\qquad
 \sum_\omega W_b(\omega)F_b(\omega)^2\le R.
$$
For either pointwise control above, the corresponding weight can be chosen separately for each sample and label. Applying Cauchy on the support of each $F_b$ and summing gives
$$
 \sum_b\bigg(\sum_\omega(p-q)F_b\bigg)^2\le RhD(p\Vert q).
$$
Now take $F_b$ to be the fraction of ports with output $b$ minus the indicator of centre $b$. Then $h=4$ and the inner sum is $r_b-\mu_b-(r_b^0-\mu_b^0)$. Whenever $\mu_b\ge v>0$ and $\mu_b/2\le\mu_b^0\le2\mu_b$, the pointwise comparison gives
$$
 D_1\le272D_0+\frac{4Rh}{v}D_s.
$$
These finite statements are in [Sparse.lean](../../../lean/lean-4.34.1/Response/Regular/Sparse.lean) and [Transfer.lean](../../../lean/lean-4.34.1/Response/Regular/Transfer.lean).

In the application choose the second weight with $L=(\log m)/2$ on the double-wildcard entry when both centres are hard. The second moments in Warning II give $O(\log m/(md^2))$ under the actual law and $O((\log m)^2/(m^2d^2))$ under the product law there. Multiplication by $2/L$ and $4e^L$ respectively brings both to $O(1/(md^2))$. Elsewhere use the first weight. The port and centre marginals have the same leading terms, so the factor-two comparison holds for large $m$, with $v=\Theta(m^{-2})$. This yields $D_1\le272D_0+O(mD_s/d^2)$. The star estimates used in this substitution are separate from the finite inequalities.
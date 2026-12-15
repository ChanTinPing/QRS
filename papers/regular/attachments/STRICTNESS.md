# A finite criterion for the low-overlap conclusion

Here is a way to check the constants in [Warning II](WARNING-LOW.md) without asymptotic notation. It also specifies which model estimates must still be supplied. All distributions are finite. The reference star law is positive on its alphabet of valid stars.

## Port comparison

Write $v$ for a common positive lower bound on $\mu$. Suppose each centre-to-port displacement vector has at most $k_0$ nonzero coordinates. Let $R_0$ bound the weighted second moment of each displacement coordinate using the weights in [the sparse estimate](SPARSE.md). Put $b=4R_0 k_0/v$. With $U,L$ from [the edge comparison](EDGE-ENTROPY.md), assume $b(d/2)520U\le1/2$. The centre comparison and feasibility give
$$
 D_1\le272D_0+bD_s,\qquad
 D_s\le(d/2)(520U D_1+260L E).
$$
Consequently $D_1\le544D_0+S E$ for $S=260bdL$. This is [port_divergence](../../../lean/lean-4.34.1/Response/Regular/PortDivergence.lean), including the sparse test and edge bound. The intended scales are $v\asymp m^{-2}$, $k_0\le4$, $R_0=O((md^2)^{-1})$, $L=O(\log m)$ and $U=O(1)$. Then $bd=O(m/d)$ and $S=O(1)$.

## Strictness

Use the weighted reference $W_{ab}=r_aW_a(b)$, the modified tests of [Exceptional rows](RARE.md), and
$$
 w=\frac{4\tau}{u}(K+1+\log(1+C/\tau)),\qquad
 X=\sum W-1,\qquad \mathcal G=\sum r^0_a\log G_a.
$$
Take $t>0$ in the gauge. Besides the port estimate, use the following sufficient bounds:
$$
 X\le A D_1,\qquad
 \mathcal G\le D_0/4+(dt/12)E,\qquad
 544d(A/2+w)\le1/4,\qquad d(A/2+w)S\le dt/24.
$$
The [hard-block estimate](HARD-BLOCK.md) supplies a choice of $A$. The bound on $\mathcal G$ requires the model-specific local star analysis and [summation](SUM.md). Positivity and the finite directional inequality now imply
$$
 0\le\mathcal F\le-D_0+d(X/2-tE/6+wD_1)+\mathcal G
 \le-D_0/2-(dt/24)E.
$$
Thus $E=D_0=D_1=0$. Equality of port laws and zero squared Hellinger distance give $H=W=H^\circ$, including zero cells. Feasibility implies zero star divergence, proving equality of the joint star law with its product reference.

[LowUnique](../../../lean/lean-4.34.1/Response/Regular/LowUnique.lean) proves the last implication from the finite hypotheses on the star law, the port law, the tests, and their estimates. It invokes the finite directional theorem internally and uses [Absorb](../../../lean/lean-4.34.1/Response/Regular/Absorb.lean) for the scalar and equality steps. The comparison and mass estimates are separate lemmas with detailed sufficient conditions. Proving the required uniform bounds for the specific warning stars, particularly the weighted second moments and the pinned conditional expectations, is still necessary to obtain (1) without these hypotheses.
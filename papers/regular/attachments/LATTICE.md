# Uniform Gaussian tails on translated lattices

The lattice-tail step in [Marked Pairings, §4](MARKED-PAIRINGS.md) uses a bound uniform in both the mesh and the translate. Here is an explicit version. Let $S$ be any finite subset of $\mathbb Z^r$, $u\in\mathbb R^r$, $L\ge1$, $c>0$. Suppose
$$
 Q(x)\ge \sum_i ((x_i+u_i)/L)^2,\qquad
 w(x)L^r\le e^{-2c Q(x)}\qquad(x\in S).
$$
Then for any real $R$,
$$
 \boxed{\quad \sum_{x\in S:\,Q(x)\ge R} w(x)
 \le e^{-cR}\left[2 e^{2c}(1+c^{-1})\right]^r.\quad}
$$
In particular the right hand side is independent of $L$ and $u$.

In one dimension put $a=(i+u)/L$. Since $|i+\lfloor u\rfloor|/L\le|a|+1\le a^2+2$, the Gaussian is bounded by $e^{2c}e^{-c|i+\lfloor u\rfloor|/L}$. Splitting at zero bounds the sum by $2e^{2c}/(1-e^{-c/L})$. The exponential tangent inequality yields
$$
 \frac1{1-e^{-c/L}}=1+\frac1{e^{c/L}-1}\le1+L/c\le L(1+c^{-1}).
$$
Enlarge any finite set to the product of its projections. The sum of the product Gaussian factors, giving the $r$th power of this bound. On the specified tail take out one factor $e^{-cR}$ and apply the same estimate to the remaining Gaussian. This proves the claim, including $r=0$.

In the paper use lattice-basis coordinates on the **actual support** of the zero-difference slice, $r=\dim\mathcal J-h$, and $L=\sqrt N$. The squared norm in these coordinates is bounded by a fixed multiple of the ambient squared norm because the basis map on this subspace is injective. Adjust $c,R$ by that fixed multiple and divide out the constant in the pointwise bound. The translate may vary with $N$ and prescribed ports. [Lattice.lean](../../../lean/lean-4.34.1/Response/Regular/Lattice.lean) formalizes the finite bound. This argument uses the Gaussian upper bound from exponential tilting and does not supply the local limit theorem itself.
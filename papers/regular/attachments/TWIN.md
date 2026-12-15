# Balanced extensions from two choices per vertex

This alternative to the local-limit calculation in [Warning I §4](WARNING-REDUCTION.md) works on each individual warning network. It only uses the network and finite averaging modules. Its Lean entry point is [Response.Regular.Twin](../../../lean/lean-4.34.1/Response/Regular/Twin.lean).

## Statement

Let $G$ be a network with reversal without fixed points and $m$ a warning satisfying the existing [eligibility conditions](../../../lean/lean-4.34.1/Response/ER/Fibre.lean) with parameters $\delta,g,r,b$. These provide, in particular, $b$ isolated soft vertices, a partition stable along residual edges unless both endpoints are exposed, and the bound
$$
  2|T| \sum_v |\{w:g(w)=g(v)\}| \le \delta^2.
$$
For $t\in T$ let $f_t(v,c)\in[0,1]$. Write $\lambda_t(v)$ for the mean of this test over the individual list of available colours at $v$.

For $\delta>0$, [plenty](../../../lean/lean-4.34.1/Response/Regular/Twin.lean) gives at least $2^b/2$ distinct list extensions $a$ satisfying
$$
 \left|\sum_v(f_t(v,a(v))-\lambda_t(v))\right|\le 2\delta
 \quad\text{for all }t.
$$
Every clash has two exposed endpoints. In the forest case every constructed extension is proper. No assertion about marginals under the uniform measure on all extensions is needed.

## Proof

Choose two distinct available colours at every soft vertex and repeat the sole colour at every hard vertex. Independently permute each available list. For either chosen entry at a site the resulting colour is uniform on that list, by swapping the original entry with every other position and averaging. Use [the simultaneous variance bound](../../../lean/lean-4.34.1/Response/ER/Balance.lean) on the mean of the two test values. This fixes two entries at every site whose pair averages have all test totals within $\delta$ of the sums of $\lambda_t$. The variance bound allows the given blocks, even though different sites are independent in this step.

On any residual edge both vertices are soft. Given two distinct colours at each end, there is a bijection of the two pairs which avoids equal colours. If the current ordering has a collision then reversing one pair removes every collision. Repeated leaf removal and reinsertion therefore orients all pairs in the unexposed residual forest, so that taking the same bit at the two ends of any of its edges gives unequal colours. Exposed vertices form a union of residual components.

Use a separate fair bit in each block, giving the isolated soft sites their own independent bits. Every assignment of bits produces an admissible extension. Apply the simultaneous variance bound a second time, now centering on the fixed pair averages. At least half the bit assignments are within $\delta$ in all test totals. For counting, one may start with a bit at every vertex and use just the representative of each block. Appending all bits outside the chosen isolated set to a colouring determines the full bit string since the isolated colours determine their own bits. This gives the claimed multiplicity. The two tolerances add to $2\delta$.

The reverse count via a fixed extension remains unchanged. This lemma is compatible with the exposed-vertex budget used for the sparse model as well as an empty exposed set in the regular model.
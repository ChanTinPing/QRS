# An explicit small fixed point without optimal couplings

For $k\ge 10000$ and $(2k-1)\log k-2\le d\le(2k-1)\log k$ there is exactly one fixed law of $T_d$ with mean at most $2/(k-1)$. This version uses a wider ball than [ER I](ER-OPTIMIZER.md), so it can also identify any solution in the smaller ball. The numerical cutoff applies only to this lemma.

## Keeping the denominators out of the estimate

Given the input list, let $M$ count the missing colours, $p_i=(1-u_i)/k$ and $a=\prod_i(1-p_i)$. The [first two factorial moments](../../../lean/lean-4.34.1/Response/ER/Occupancy.lean) are
$$
\mathbb E M=ka,\qquad
\mathbb E[M(M-1)]=k(k-1)\prod_i(1-2p_i)\le k(k-1)a^2.
$$

Write $r_0=(k-1)a$. If $r_0\ge1$, then $\beta\le r_0$. Otherwise Bonferroni gives $Z\ge ka(1-r_0/2)$ and $Y\le kar_0/2$, again giving $\beta\le r_0$. The [Poisson generating function](../../../lean/lean-4.34.1/Response/ER/Mean.lean) now yields
$$
\mathbb E_{T_dP} U\le (k-1)\exp[-d(1-\mathbb E_P U)/k].
$$

For $r=2/(k-1)$, $e^{-d(1-r)/k}\le 2/k^2$ throughout the interval. Thus the closed mean ball is invariant. The continuous objective attains a minimum there. The segment from any minimizer in the ball to its image stays in the ball. The [first variation](FIRST-VARIATION.md) along just this one segment proves existence of a fixed point there.

## Compare expectations directly

Say that two laws differ by at most $C$ on unit Lipschitz tests if for each $L$-Lipschitz real $f$ the difference of its two expectations has absolute value at most $LC$. The bound $C=2$ follows by subtracting $f(0)$.

[Changing a single letter](../../../lean/lean-4.34.1/Response/ER/Lip.lean) with the others held fixed changes $\beta$ by at most $6(k-1)a/k$ times the change of its parameter. Here $a$ omits the changed position. Indeed the change of $Z$ depends on lists missing exactly one colour. For $Y$ the corresponding count is exactly two. This gives a finite difference bound without differentiability assumptions.

Replace $j+1$ input laws one at a time. At each step the other $j$ inputs are independent and have means at most $r$, even though some have the first law and the others have the second. Hence $\mathbb E a\le(1-(1-r)/k)^j$. Using the test bound for the distinguished input and summing over the Poisson length gives a new bound $cC$, where
$$
c=\frac{6d(k-1)}k\exp[-d(1-r)/k]<1.
$$

Two fixed points then differ by at most $2c^n$ for every $n$. All their moments agree, and polynomial approximation identifies their laws. This proves uniqueness without constructing a transport plan. The [finite replacement](../../../lean/lean-4.34.1/Response/ER/Replace.lean), [probability-law contraction](../../../lean/lean-4.34.1/Response/ER/Contract.lean) and [explicit interval](../../../lean/lean-4.34.1/Response/ER/Window.lean) are separate Lean results.

This argument does not classify larger-mean fixed points or prove the colourability direction.

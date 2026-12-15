# Arithmetic of the fixed point

Here is the proof used in [the Lean module](../../../lean/lean-4.34.1/Response/Regular/Arithmetic.lean) for the exclusion in [Warning I, §1](WARNING-REDUCTION.md). It works for every $k=m+1\ge3$ and $d=n+1\ge3$.

Write $u=1/p$. Set $C_{0,j}=X^j$, $C_{r,0}=0$ for $r>0$, and
$$
 C_{r,j+1}=(X-r)C_{r,j}+C_{r-1,j}.
$$
For integral $X\ge k$, $r!C_{r,j}$ counts words on $X$ letters containing all $r$ designated letters. Indeed one may choose the final letter outside the designated set, or choose it within the set and require all the other $r-1$ letters in the prefix. Inclusion-exclusion thus gives $R_j=X^j-k!C_{k,j}$ as in Warning I, identically as polynomials since the two sides agree at infinitely many integers. Alternatively use the recurrence directly with probabilities by dividing by $u^{j+1}$.

The recurrence gives $C_{r,j}=0$ for $j<r$ and degree at most $j-r$ otherwise. Consequently
$$
 F=X^n+m!\big((X^2-k)C_{k,n}-XC_{k,n+1}\big)
$$
is monic, including when one of the correction terms vanishes. We have $-kF=(X^2-k)R_n-XR_{n+1}$. At the fixed point $F(u)=0$, so $u$ is integral. Take any maximal ideal of the integers containing $m$ and a maximal ideal above it in the ring of real algebraic integers. Reduction gives $u^n=0$ in the residue field because $m$ divides $m!$. Hence $u=0$, $k=1$ and $R_{n+1}=0$ in that field. The equality $R_{n+1}^2=(u^2-k)^{n+1}$ would imply $0=(-1)^{n+1}$ there.
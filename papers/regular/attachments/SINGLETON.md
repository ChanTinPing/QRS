# Two factorial moments suffice for the port discrepancy

For [Warning II (5)](WARNING-LOW.md) let $p,q$ denote the actual and reference star-pair laws and $X,Y$ the numbers of changed ports in the respective coordinates. A change replaces a hard centre colour by a wildcard. Let $z_b$ be the fraction of outputs equal to label $b$ minus the indicator of centre $b$.

Call a star pair near $b$ if **either** centre coordinate agrees with the corresponding coordinate of $b$, including agreement of wildcards. This choice allows a uniform treatment of all labels. If the pair is near, counting changes gives $d^2 z_b^2\le(X+Y)^2$. Otherwise, an output equal to $b$ requires both changes at the same position. Then $d^2 z_b^2\le XY$. Also the vector $z$ is supported on the at most four labels obtained by masking any subset of the two coordinates. [Move](../../../lean/lean-4.34.1/Response/Regular/Move.lean) proves these statements for arbitrary change patterns.

Use the following upper bounds:

* Each one-coordinate centre probability under $p+q$ is at most $u$. The total mass of near pairs under $p+q$ is then at most $2u$.
* Under $p$ we have $\mathbb E(X+Y)\le2M$, and under $q$ we have $\mathbb E(XY)\le M^2$.
* Under each law $\mathbb E F\le 2N$ for $F=X(X-1)+Y(Y-1)$.

Take $L\ge2$. Use weight $W=2(p+q)$ on near pairs and $W=2p/L+4e^Lq$ elsewhere, as permitted by [the sparse entropy bounds](SPARSE.md). Since $x^2\le1+2x(x-1)$ for every real $x$,
$$
 (X+Y)^2\le4(1+F),\qquad 2XY\le F+X+Y .
$$
No tail cut or third factorial moment is needed. Summing the resulting pointwise estimates gives, for each $b$,
$$
 \sum W z_b^2\le R_0=
 \frac{8(2u+4N)+(2/L)(N+M)+4e^LM^2}{d^2}.
$$
The sparse test yields
$$
 \sum_b\left(\sum (p-q)z_b\right)^2\le4R_0D(p\|q).
$$
See [Clip](../../../lean/lean-4.34.1/Response/Regular/Clip.lean) and [Singleton](../../../lean/lean-4.34.1/Response/Regular/Singleton.lean). The first bound supplies the weighted moment used in [the port comparison](STRICTNESS.md). With $u=O(1/m)$, $M=O((\log m)/m)$, $N=O((\log m)^2/m^2)$ and $L=(\log m)/2$, it gives $R_0=O(1/(md^2))$. These moment and marginal bounds for the specific planted law still need to be supplied.
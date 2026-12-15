# From a paired spectrum to the residual cycle constant

This gives the numerical cancellation used in [Warning I, §7](WARNING-REDUCTION.md). It is stated for the **real** spectrum in that application. The more general marked operator need not have real spectrum. In the warning calculation the diagonal blocks have the real colour and two-state eigenvalues, a scalar times pair reversal on the hard off-diagonal differences by colour symmetry, and a scalar times the off-diagonal all-ones matrix on the wildcard differences. The off-block terms do not change the spectrum.

Write $D=d-1$ and let $x_i$ be the nonconstant eigenvalues, counted with algebraic multiplicity. Put $P=\det'(I-D\mathcal B)>0$. In the product operator the old eigenvalues occur twice, and the remaining modes are the pairwise products. Consequently the two-replica determinant is $P^2P_2$, where
$$
 P_2=\prod_{i,j}(1-Dx_ix_j).
$$
Use the indexing $\ell=n+1$ for cycle lengths in the formulas below, so $\lambda_n=D^{n+1}/(2(n+1))$, $a_n=1+\sum_i x_i^{n+1}$. Under $|Dx_ix_j|<1$,
$$
 -\tfrac12\log P_2=\sum_{n\ge0}\lambda_n(a_n-1)^2.
$$
Only the pair products enter the series. No restriction $|Dx_i|<1$ is necessary on individual negative eigenvalues.

For residual-cycle traces $b_n$, put $u_n=a_n-b_n$, $A=\sum_n\lambda_n b_n$ and $B=\sum_n\lambda_n(2a_n b_n-b_n^2)$. Remove loops and doubles by setting
$$
 p_0=e^{-\lambda_0-\lambda_1},\qquad
 c_1=P^{-1/2}e^{-A-\sum_{n<2}\lambda_nu_n},\qquad
 c_2=(P^2P_2)^{-1/2}e^{-B-\sum_{n<2}\lambda_nu_n^2}.
$$
Then
$$
 \frac{c_2p_0}{c_1^2}=\exp\left(\sum_{n\ge2}\lambda_n(u_n-1)^2\right).
$$
This follows by adding $2A-B$ to the first log series and removing its first two corrected terms. If $D\ge2$ and every $u_n$ for $n\ge2$ is positive, there is a common positive lower bound. Indeed $\lambda_n\ge1$, so the summands tending to zero force $u_n\to1$.

[Trace](../../../lean/lean-4.34.1/Response/Regular/Trace.lean) proves the series and both cancellations for real inputs satisfying the stated product bound and summability assumptions. [FromCycles](../../../lean/lean-4.34.1/Response/Regular/FromCycles.lean) proves the uniform lower bound and combines the identities with the [factorial-moment sieve](FACTORIAL.md) and [finite likelihood projection](CONDITIONING.md) on the uniform regular graph law. Its theorem takes as input a sound nonnegative weight, both sets of mixed factorial moment limits and a second moment with limsup at most $c_2p_0/c_1^2$. Verifying these inputs for the warning count and deriving the real spectrum and determinant factors of the concrete matrices remain model-specific obligations.
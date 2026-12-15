# A triangular formulation of the cycle calculation

In the warning application use a real triangular matrix $M$ representing the restriction of $RT$ to nonconstant functions. The existence of such a basis follows from the real diagonal-block spectra described in [Warning I, §3](WARNING-REDUCTION.md). The varying matrix in [the Schur complement proof](SCHUR.md) is written in orthonormal coordinates. Determinants and traces are unchanged when the triangular representation is used instead.

Write $x_i=M_{ii}$ and $D=d-1$. Then for every $j\ge1$
$$
 \operatorname{tr}(M^j)=\sum_i x_i^j,\qquad
 \det(I-DM)=\prod_i(1-Dx_i).
$$
In lexicographic order the Kronecker product $M\otimes M$ is triangular too, with diagonal $x_i x_j$. Thus
$$
 \det(I-D(M\otimes M))=\prod_{i,j}(1-Dx_ix_j).
$$
For $0\le t\le1$ both determinants at $tD$ are positive provided $Dx_i<1$ and $|Dx_ix_j|<1$ for all $i,j$. There is no requirement that $|Dx_i|<1$. The tensor-square nonconstant space also includes two copies of the original nonconstant space, accounting for the factor $\det(I-DM)^2$ multiplying the paired determinant in [the ratio calculation](TRACE.md).

[Operator.lean](../../../lean/lean-4.34.1/Response/Regular/Operator.lean) proves the displayed identities in the triangular representation, including the paired trace series and positivity along the full path. Its final result, `from_operator`, uses the matrix entries, cycle exclusions, a nonnegative weight on graphs and its mixed moment estimates to conclude $\Pr(\chi\le k)\to1$ for the actual simple regular graph law. This is an implication with explicit input estimates, not an unconditional verification of the warning count.
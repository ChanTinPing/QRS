# The covariance determinant and a simpler warning stability test

We detail the algebra of [Marked Pairings (9)](MARKED-PAIRINGS.md) and its specialization to [Warning I](WARNING-REDUCTION.md). Work in orthonormal coordinates for the weighted inner product on the nonconstant space. Split the coordinates into the antisymmetric difference space and its orthogonal complement. Write
$$
 S=\begin{pmatrix}A&B\\C&D\end{pmatrix},\qquad
 R_{\rm full}=\begin{pmatrix}-I&0\\0&R\end{pmatrix},
 \quad E=I+R,\quad S_c=D-CA^{-1}B.
$$
Here $D$ denotes a block of $S$. Assume $A,E$ invertible. We may reverse the factors in the determinant of $I-R_{\rm full}(S-I)$. The resulting blocks are $A,-BR,C,E-DR$. The Schur complement is $E-S_cR=(I-S_c(I-E^{-1}))E$. Thus
$$
 \det(I-R_{\rm full}(S-I))=\det A\,\det E\,\det(I-S_c(I-E^{-1})).
$$
This is [schur_factor](../../../lean/lean-4.34.1/Response/Regular/Schur.lean). The covariance $S$ itself can be singular.

For warning ports reversal is deterministic, including for two replicas. Its complement to the negative eigenspace is the positive eigenspace, hence $R=I$. The formula simplifies to
$$
 \det(I-R_{\rm full}(S-I))=\det A\,\det(2I-S_c).
$$
Now interpolate $S$ linearly from the identity to its actual value. In orthonormal coordinates $C=B^\top$. The block $A$ stays positive definite by convexity and the difference lattice condition. Under the spectral hypotheses of Marked Pairings the determinant on the left never vanishes. Thus $2I-S_c$ stays positive definite. This shows directly that every nonzero eigenvalue of $S_c$ is less than two, the required Gaussian exponential-integrability margin since $W=I/2$. This argument requires no continuous choice of square roots of possibly degenerate covariances.

[Positive.lean](../../../lean/lean-4.34.1/Response/Regular/Positive.lean) proves the determinant specialization and the full path argument from invertible blocks and a nonvanishing determinant. The positive definite locus is relatively closed because a positive semidefinite nonsingular matrix is positive definite. It is relatively open by compactness of the unit sphere. The spectral and lattice estimates checking the hypotheses for the concrete port operators and the local limit analysis remain separate.
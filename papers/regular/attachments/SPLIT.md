# Determinant of the restricted Gaussian

The lattice in [the central sum](MESH.md) is given by an integral isomorphism $E=[Y\ Z]$ from a free block $I$ and a constraint block $J$ to the full word space $X$. All index sets are finite. The entries may be large integers. There is no orthogonality assumption on $E$.

Let $P$ be a positive definite real symmetric matrix on $X$, $D$ such a matrix on $J$, and $B$ the last rows of $E^{-1}$ multiplied on the left by $D$. Let $T$ be any $K\times X$ matrix. Define
$$
 U=Y^*P^{-1}Y,\quad Q=U-\tfrac12(TY)^*(TY),\quad
 S=\begin{pmatrix}A&C\\ C^*&F\end{pmatrix}
  =\binom{B}{T}P\binom{B}{T}^*,\qquad R=\operatorname{diag}(-I_J,I_K).
$$

**Proposition.** Suppose $\det(I-tR(S-I))\ne0$ for every $0\le t\le1$. Then $Q$ is positive definite and

$$
 2^{|K|}\det Q\ (\det D)^2\det P=\det(I-R(S-I)).
$$

[Split.compute](../../../lean/lean-4.34.1/Response/Regular/SplitCompute.lean) checks this formula. It allows arbitrary dependence among the rows of $T$, including null directions. [Split.action](../../../lean/lean-4.34.1/Response/Regular/SplitAction.lean) computes $x^*Qx$ as $\sum_i (Yx)_i^2/p_i-\tfrac12\sum_j(TYx)_j^2$ for $P=\operatorname{diag}(p)$.

## Proof

Since $BZ=D$, $A$ is positive definite. The row frame $W$ obtained by stacking $Y^*P^{-1}$ above $B$ satisfies
$$
 WPW^*=\operatorname{diag}(U,A),\qquad
 WE=\begin{pmatrix}U&Y^*P^{-1}Z\\0&D\end{pmatrix}.
$$
The integer inverse of $E$ gives $\det(EE^*)=1$. Thus $\det A=\det U\,(\det D)^2\det P$. This calculation is verified even when $X$ and $I\sqcup J$ have different type names by [Split.gram](../../../lean/lean-4.34.1/Response/Regular/SplitExchange.lean), [Split.unimodular](../../../lean/lean-4.34.1/Response/Regular/SplitUnimodular.lean) and [Split.volume](../../../lean/lean-4.34.1/Response/Regular/SplitVolume.lean).

The right inverse $PW^*\operatorname{diag}(U^{-1},A^{-1})$ is also a left inverse. Multiplying by $P$ gives
$$
 P=YU^{-1}Y^*+PB^*A^{-1}BP.
$$
Hence $TYU^{-1}(TY)^*=F-C^*A^{-1}C$ by [Split.conditional](../../../lean/lean-4.34.1/Response/Regular/SplitProject.lean).

Along $S_t=(1-t)I+tS$ the upper left block remains positive definite. The determinant assumption keeps the complementary symmetric Schur matrix nonsingular. It begins at the identity, so [continuity](../../../lean/lean-4.34.1/Response/Regular/Positive.lean) gives $M=2I-F+C^*A^{-1}C>0$ at the endpoint. The determinant at that point is $\det A\det M$. See [Split.shift](../../../lean/lean-4.34.1/Response/Regular/SplitShift.lean).

Take opposite Schur complements of
$$
 \begin{pmatrix}U&(TY)^*\\ TY&2I\end{pmatrix}.
$$
They are $M$ and $Q$. Therefore $Q>0$ and $2^{|K|}\det Q=\det U\det M$. Combining the two determinant evaluations proves the formula. See [Split.schur](../../../lean/lean-4.34.1/Response/Regular/SplitSchur.lean) and [Split.stability](../../../lean/lean-4.34.1/Response/Regular/SplitKernel.lean).

The model-specific tasks are to identify the two slot maps and verify nonsingularity for the actual warning transitions. The abstract calculation requires no inverse of the full slot covariance.

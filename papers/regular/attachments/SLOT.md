# From the signed covariance to the port transition

Use [the notation of the Gaussian calculation](MASS.md) with $d=n+1\ge2$. Each port state $a$ is ordered. Let $\bar a$ be its reversal. Keep the absent states, setting their rows and columns equal to zero. Write $H_a$ for the probability of a state at a uniformly chosen slot. Define
$$
 K_{ab}=\frac{\mathbb E[N_{\bar a}(N_b-\mathbf1_{b=\bar a})]}
                    {d(d-1)H_a},\quad
 W_{ab}=\mathbf1_{H_a>0}H_b,\quad Z=K-W
$$
where a zero denominator gives zero. This uses all ordered choices of two distinct slots. In particular it requires no permutation symmetry of the star law. The states are reversed *before* the second port is selected.

[Slot.path_factor](../../../lean/lean-4.34.1/Response/Regular/SlotFactor.lean) gives for every real $t$
$$
 \Delta(t)=(1+t)\det(I-tnZ).
$$
Hence if $\det(I-sZ)\ne0$ on $[0,n]$, both the central limit and the full low upper bound use the constant
$$
 C=\det(I-nZ)^{-1/2}.
$$
[Slot.local_limit and Slot.low_limit](../../../lean/lean-4.34.1/Response/Regular/SlotLimit.lean) give the sequence and uniform versions. Verifying this remaining spectral criterion for the concrete transitions is a separate task.

## Proof

1. Let $G$ have entries $N_a(x)-dH_a$. Let $L$ be the row transform taking reversal differences and sums with the normalizations of [Exact Gaussian mass](MASS.md), using zero in the extra antisymmetric row. Let $E$ be the matrix with this row all ones and other rows zero. Then $\binom BT=LG+E$. Put $D=d\operatorname{diag}(H)$. The two orthogonality identities are
$$
 LDL^*+EPE^*=I,\qquad
 (L^*RL)_{ab}=\mathbf1_{b=\bar a}/(dH_a).
$$
[The first](../../../lean/lean-4.34.1/Response/Regular/SlotIdentity.lean) separates disjoint orbits and uses $2dH_a/(\sqrt{2dH_a})^2=1$ on a two-element orbit. [The second](../../../lean/lean-4.34.1/Response/Regular/SlotFlip.lean) subtracts the product of the differences from the product of the sums. The diagonal terms cancel on each nontrivial orbit. Both identities include the single live self state.

2. Centering gives $GPE^*=0$ and [the covariance identity](../../../lean/lean-4.34.1/Response/Regular/SlotCentred.lean) yields $S-I=L(GPG^*-D)L^*$. Applying the [rectangular determinant identity](../../../lean/lean-4.34.1/Response/Regular/SlotSylvester.lean) replaces $R(S-I)$ by $L^*RL(GPG^*-D)$. The $a,b$ entry of $GPG^*-D$ equals
$$
 \mathbb E[N_a(N_b-\mathbf1_{a=b})]-d^2H_aH_b.
$$
After reversal and row division the matrix is therefore $nK-dW$ by [Slot.extract](../../../lean/lean-4.34.1/Response/Regular/SlotStep.lean).

3. Each occurrence of state $a$ has $d-1$ partners. The factorial moments are symmetric and vanish on absent rows. This proves [stationarity and both projection identities](../../../lean/lean-4.34.1/Response/Regular/SlotStationary.lean), $KW=WK=W$. As $W^2=W$, the factorization is
$$
 I-t(nK-dW)=(I+tW)(I-tnZ).
$$
The rank-one factor has determinant $1+t$ since the live states carry total mass one. At $t=1$ this gives precisely the factor two that cancels the loop normalization of the Gaussian calculation.

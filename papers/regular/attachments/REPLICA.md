# Two-copy determinant and a four-level spectral test

Fix $d=n+1\ge2$ and the scalar warning solution. Use $K,W$ as in [Port transition](SLOT.md) and write $Z=K-W$. Here $Z$ is a matrix, distinct from the scalar partition function $Z_n$.

## Exact factorization

For a uniform ordered choice of distinct slots the two copies are read at *the same* two positions. A product law on stars does not alone identify the corresponding transition as a tensor product if the slot law varies with position. [Slot.two_perm](../../../lean/lean-4.34.1/Response/Regular/SlotPermutation.lean) proves that the planted single-star law is invariant under every permutation of the slots and the output labels transform equivariantly. Thus at every ordered choice of distinct positions the two-copy marginal is the product of the same single-copy marginal. After interchanging the middle entries of a state, [Slot.tensor_step](../../../lean/lean-4.34.1/Response/Regular/SlotReplica.lean) gives $K_2=K\otimes K$. This remains true at zero port masses. Likewise $W_2=W\otimes W$.

From $WZ=ZW=0$ the three terms
$$
 K_2-W_2=Z\otimes W+W\otimes Z+Z\otimes Z
$$
annihilate each other. Using the rank-one presentation $W=uv^*$ with $v^*u=1$ and the rectangular determinant identity gives
$$
 \det(I-s(K_2-W_2))=\det(I-sZ)^2\det(I-sZ\otimes Z).
$$
[Slot.double_det](../../../lean/lean-4.34.1/Response/Regular/SlotDouble.lean) proves this for all real $s$, with no nonsingularity assumption.

## A test using observables

Suppose linear observables $\ell_i$ indexed by the state space separate vectors. Assign levels $r_i$ such that
$$
 \ell_i(Zv)=x_i\ell_i(v)\quad
 \text{whenever }\ell_j(v)=0\text{ for every }r_j<r_i.
$$
After the invertible change of coordinates the matrix has no entry from a higher level to a lower one or between different coordinates of the same level. On tensor squares use the sum of the levels. Thus the diagonal of the tensor square lists the $x_ix_j$. These arguments require no diagonalizability. [Slot.Flag](../../../lean/lean-4.34.1/Response/Regular/SlotFlag.lean) and [the determinant lemmas](../../../lean/lean-4.34.1/Response/Regular/SlotFlagDet.lean) compute determinants and traces.

Assuming $n x_i<1$ and $|n x_i x_j|<1$ for all $i,j$, both spectral criteria hold. Moreover
$$
 \operatorname{tr} K^\ell=1+\sum_i x_i^\ell,\qquad
 \frac{C_2}{C_1^2}=
 \exp\left(-\frac12\log\prod_{i,j}(1-n x_i x_j)\right).
$$
The first identity is for positive $\ell$. The second concerns the unpruned constants. See [Slot.matched](../../../lean/lean-4.34.1/Response/Regular/SlotTrace.lean). The previously checked [trace series](../../../lean/lean-4.34.1/Response/Regular/Trace.lean) expands its logarithm as $\sum_{\ell\ge1} n^\ell(\operatorname{tr}K^\ell-1)^2/(2\ell)$, without expanding the single determinant at the potentially large negative mode.

## Warning observables

Write $*$ for the wildcard and $v(y,x)$ for a real function of a port. Use the hard differences $h_{ij}=v(i,j)-v(*,j)$ for distinct hard $i,j$, soft differences $u_i=v(i,*)-v(*,*)$, and base differences $w_i=v(*,i)-v(*,*)$. The following action laws suffice.

* At level zero the forbidden coordinates $v(i,i)$ go to zero. Hard differences go to $D h_{ji}$. Read each unordered pair by its sum and difference.
* Once the preceding differences vanish the soft vector goes to $D((\sum_i u_i)\mathbf1-u)$.
* Once both sets of differences vanish the base vector goes to $c(\sum_i w_i)\mathbf1-bw$.
* Finally on functions constant on all active states the value of $Zv$ at $(*,*)$ is zero.

For either vector use the sum and the differences from one fixed reference colour. [Slot.Read.inject](../../../lean/lean-4.34.1/Response/Regular/SlotDetect.lean) checks that the observables separate vectors. The eigenvalues produced by [Slot.Read.evolves](../../../lean/lean-4.34.1/Response/Regular/SlotLaws.lean) are therefore zero, $\pm D$, $(k-1)D$, $-b$ and $kc-b$, with their indexed multiplicities. It suffices that $k\ge20$, $20n<k^2$, $0\le kD\le20/k^2$, $0\le b\le2/k$ and $|kc-b|\le20/k^2$ by [Slot.Read.conditions](../../../lean/lean-4.34.1/Response/Regular/SlotEstimates.lean). Checking the action laws and scalar bounds on the concrete transition is separate from this test.

# The exact Gaussian constant for a warning model

The one-copy and two-copy models have precisely one live self-reversing port label $(o,o)$. Write $d=n+1$ for the number of sockets at a star. The full word law is $p$, its ordered port law is $H$, and $P=\operatorname{diag}(p)$. For every live nontrivial orbit choose the representative $a$ used by the integer chart. Let $\bar a$ denote the opposite orientation. Let $h$ count these orbits, and use $J$ consisting of those $h$ indices plus one extra index $0$.

For a word $x$ let $N_a(x)$ count slots carrying $a$, and put $C_a(x)=N_a(x)-dH_a$. The two real matrices on $J\times X$ used in [the determinant formula](SPLIT.md) are

$$
 B_0(x)=1,\qquad
 T_0(x)=C_{oo}(x)/\sqrt{dH_{oo}},
$$
$$
 B_a(x)=\frac{N_a(x)-N_{\bar a}(x)}{\sqrt{2dH_a}},
 \qquad
 T_a(x)=\frac{C_a(x)+C_{\bar a}(x)}{\sqrt{2dH_a}}.
$$

Put $S=\binom BT P\binom BT^*$, $R=\operatorname{diag}(-I_J,I_J)$, and $\Delta(t)=\det(I-tR(S-I))$. In particular the first row in $B$ is a mass constraint and has second moment one. Its presence does not alter $\Delta$.

**Result.** Suppose $\Delta(t)\ne0$ for all $0\le t\le1$. Then the exponential-normalized central sum of the actual model, over any joint empirical window shrinking more slowly than $N^{-1/2}$, converges to
$$
 M=\sqrt{2/\Delta(1)}.
$$
For the two-copy model the full low second moment has upper limit at most this constant under the marginal windows and hard cap of [Sharp low pairs](LOW-SHARP.md). Both conclusions are in [MeshEndpoint](../../../lean/lean-4.34.1/Response/Regular/MeshEndpoint.lean). The path criterion is still an input here.

## Slot action and the constraint determinant

For the lattice chart $E=[Y\ Z]$, [Mesh.minus_eq](../../../lean/lean-4.34.1/Response/Regular/MeshSlotMap.lean) gives $BE=[0\ D]$ where $D$ is diagonal with entries $1$ and $(2dH_a)^{-1/2}$. The tangent vector $u=Yy$ has zero total mass and ordered port displacement $v_a=d^{-1}\sum_xN_a(x)u_x$ satisfying $v_a=v_{\bar a}$. Thus
$$
 \|Tu\|^2=d\sum_a v_a^2/H_a
$$
with zero terms for absent labels and both orientations included. This calculation uses the exact disjoint decomposition in [Mesh.oriented_sum](../../../lean/lean-4.34.1/Response/Regular/MeshOrient.lean). It gives $\mathcal Q(u)=-y^*Qy/2$ for the precision matrix in [Split.compute](../../../lean/lean-4.34.1/Response/Regular/SplitCompute.lean). The [model computation](../../../lean/lean-4.34.1/Response/Regular/MeshNorm.lean) and [path criterion](../../../lean/lean-4.34.1/Response/Regular/MeshPath.lean) yield $Q>0$ and
$$
 2^{h+1}\det Q\,(\det D)^2\prod_xp_x=\Delta(1).
$$

## Integration and cancellation

Transport Lebesgue measure through the positive square root of $Q$ and integrate the resulting scalar Gaussian in each coordinate. [Mesh.gaussian](../../../lean/lean-4.34.1/Response/Regular/MeshGaussian.lean) gives $(\sqrt{2\pi})^r/\sqrt{\det Q}$ in rank $r$. The squared [Stirling prefactor](STIRLING.md) contributes
$$
 c^2=(2\pi)^{-r}\frac{\prod_a dH_a}{\prod_xp_x}
$$
where this product is over the $h$ nontrivial representatives. Finally $2^{h+1}(\det D)^2\prod_a dH_a=2$. This last factor accounts for the lone symmetric label. Multiplication and positivity give $M$ by [Mesh.Chart.mass](../../../lean/lean-4.34.1/Response/Regular/MeshMass.lean). No covariance inverse on the whole label space occurs.

# Exact centering of the first variation

**Scope.** This note concerns the uncapped test. The [revised argument](WARNING-LOW.md) uses a complementary cap on soft–soft transitions.


Let $Q_{ab}=T_{ab}/Z_a$ for [the directional test](LOCAL.md). In the logarithmic degree window, the following is verified for every symmetric port table of a valid word coupling, for all $0<t\le1/2$ simultaneously. No hard centre cutoff and no entropy comparison are needed.

First, $Q$ is exactly normalized under the planted conditional kernel in **every** row, including those of zero empirical mass. A fixed pair of prohibited labels can exclude at most $4/k$ of output mass, by the two one-coordinate margins. For $k\ge5$ some compatible output has positive mass, so every rare row has positive test mass. Ordinary rows carry at least one positive empirical entry. The gauge is positive there. Thus neither kind of row uses the zero-normalizer convention. Forbidden entries have zero unnormalized mass by the support identity. Consequently
$$
 \sum_b J_{ab}\mu_b Q_{ab}=1 .
$$
See [Compatible](../../../lean/lean-4.34.1/Response/Regular/Compatible.lean) and [TestNormal](../../../lean/lean-4.34.1/Response/Regular/TestNormal.lean).

Given the centre pair $a$, let
$$
 F_a(z)=\mathbb E_{\pi^{\otimes2}}\left[\prod_{i=1}^d
 (1+z(Q_{u_i v_i}-1))\ \middle|\ a\right].
$$
Here $(u_i,v_i)$ are the actual ports of the two words. The functions $F_a$ are polynomials with $F_a(0)=1$. The endpoint logarithm at $1$ agrees with the logarithm of the factor in (L) using Lean's convention $\log 0=0$. On the positive centre support, the endpoint itself is positive by the support argument in [LOCAL](LOCAL.md).

Differentiating the finite product at zero gives the conditional mean of $\sum_i(Q_{u_i v_i}-1)$. Summing against the centre masses therefore gives
$$
 \sum_a \mu^0_a F'_a(0)
 =d\sum_a\mu_a\sum_b J_{ab}\mu_b(Q_{ab}-1)=0 .
$$
This calculation uses the empirical law of a uniform site, without any independence assumption between sites. [FirstCancellation](../../../lean/lean-4.34.1/Response/Regular/FirstCancellation.lean) proves the derivative and the identity for general finite data. [PortCancellation](../../../lean/lean-4.34.1/Response/Regular/PortCancellation.lean) and [UniformCancellation](../../../lean/lean-4.34.1/Response/Regular/UniformCancellation.lean) specialize it to the model. This supplies the centering hypothesis for the entropy transfer in [star_sum](../../../lean/lean-4.34.1/Response/Regular/StarSum.lean). The weighted squared derivative estimate and the nonlinear remainder are separate inputs.

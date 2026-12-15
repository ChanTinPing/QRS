# The remaining local estimate in Warning II

**Scope.** This note concerns the uncapped test. The [revised argument](WARNING-LOW.md) uses a complementary cap on soft–soft transitions.


Fix $0<\eta\le10^{-6}$ and $0<t\le1/2$. Use the same recurrence, degree window and bracket as in [the port comparison](COMPARISON.md), writing $d=n+1$ for the actual star degree. Consider any coupling $\nu$ of the valid planted stars with symmetric empirical table $H$, hard centre masses at most $\eta/(k-1)$ and $\mathcal F\ge0$. The following implication is checked uniformly in all these data for sufficiently large $k$.

If the explicit conditional factors below satisfy
$$
 \sum_a r^0_a\log G_a \le D_0/4 + dt E/12,
 \tag{L}
$$
then $\nu=\pi^{\otimes 2}$. The proof of **(L) itself remains open in Lean**. In particular, the range of $\eta,t$ in the implication does not assert that (L) holds for every such choice.

## Concrete test

Write $J$ for the two-replica compatibility kernel, $R_{ab}=J_{ab}\mu_a\mu_b$ and $W_{ab}=J_{ab}r_ar_b$. Here $W$ is the joint table. For a row with $r_a\ge \tau=k^{-20}$, put $M_a(b)=\operatorname{gauge}_t(H_{ab},W_{ab};a,b)/r_a$, using [the directional gauge](STRICTNESS.md). Otherwise put $M_a(b)=J_{ab}r_b$, including when $r_a=0$. Set
$$
 T_{ab}=\frac{M_a(b)}{J_{ab}\mu_b},\qquad Z_a=\sum_b M_a(b).
$$
Use zero for the ratio on forbidden entries and one for a zero normalizer. On every positive entry of $H$ the denominator, numerator and row normalizer are strictly positive. Define $G_a$ as the conditional expectation, under the independent planted word law given centre pair $a$, of
$$
 \prod_{i=1}^d T_{u_i v_i}/Z_{u_i}
$$
where $(u_i,v_i)$ is the actual output-input pair at site $i$. A zero expectation is assigned value one. This convention affects only centres with $r_a^0=0$, since every word of positive $\nu$-mass has positive independent reference weight and positive factors at every site. See [Out](../../../lean/lean-4.34.1/Response/Regular/Out.lean), [StepMass](../../../lean/lean-4.34.1/Response/Regular/StepMass.lean), [StepNorm](../../../lean/lean-4.34.1/Response/Regular/StepNorm.lean) and [LocalFactor](../../../lean/lean-4.34.1/Response/Regular/LocalFactor.lean).

## Verification of the implication

The kernel is at most two and is at least $1/4$ on the allowed support, by the recurrence limits. Symmetry gives $H_{ab}\le r_b$, hence $r_aH_{ab}\le4W_{ab}$. The entrywise factorization uses $P_{ab}=J_{ab}r_a\mu_b$, so $P_{ab}P_{ba}=W_{ab}R_{ab}$. These checks supply the support and ratio conditions of [low_criterion](../../../lean/lean-4.34.1/Response/Regular/LowCriterion.lean).

Use $u=1/(16k^2)$ and $A=32\eta/(k\log k)$. By [the absolute excess estimate](SQUARES.md), $\sum W-1\le A D_1$. The penalty in the strictness criterion satisfies
$$
 w=\frac4u\,\tau(3+\log(1+4/\tau))\le \frac{1536\log k}{k^2}
$$
for $k\ge5$ and $\log k\ge1$. Indeed $1+4k^{20}\le k^{21}$. As $d/(k\log k)\to 2$,
$$
 d(A/2+w) \le 48\eta + 4608\,(\log k)^2/k .
$$
Eventually the right side times $544$ is at most $1/4$ and times $15\,000\,000$ is at most $dt/24$. See [PenaltyScale](../../../lean/lean-4.34.1/Response/Regular/PenaltyScale.lean) and [ScaleReady](../../../lean/lean-4.34.1/Response/Regular/ScaleReady.lean). Together with [the port comparison](COMPARISON.md) and (L), these are precisely the conditions used for strictness.

[LocalCriterion](../../../lean/lean-4.34.1/Response/Regular/LocalCriterion.lean) specializes this proof to valid word couplings. [uniform_local](../../../lean/lean-4.34.1/Response/Regular/LocalLimit.lean) supplies the full quantifiers. The proof of (L) would still require the model-specific conditional estimates in Warning II, including control of ordinary row marginals, the low-order pinned factors, and the irregular rows.

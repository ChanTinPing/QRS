# Signed marginal estimates for soft rows

The derivative in [SWITCH](SWITCH.md) uses only rows with at least one wildcard. We derive estimates for those rows which do not require a cap on the empirical conditional input probabilities.

Fix a soft output label $a$. Write $r$ for the output law, $\mu$ for the independent port law, $J$ for the tensor kernel, $x_b=H_{ab}/r_a$, $y_b=J_{ab}r_b$, $P_b=J_{ab}\mu_b$, and
$$
 e=\sum_b(\sqrt{x_b}-\sqrt{y_b})^2,\quad
 D=\sum_b(r_b-\mu_b)^2,\quad V=\sqrt{kD+e},\quad z=k^{-1/2}.
$$
As before, zero divided by zero in the definition of $x$ is zero. Let $m$ be the raw conditional row of the capped test. On a tiny row $m=y$, otherwise $m_b=M_{ab}/r_a$ where $M$ is the capped gauge table. The shift of the normalized test is $v_b=m_b/\sum m-P_b$. The formulas hold even at forbidden ports by [RawRow](../../../lean/lean-4.34.1/Response/Regular/RawRow.lean) and [ShiftedVariation](../../../lean/lean-4.34.1/Response/Regular/ShiftedVariation.lean).

Assume the one-coordinate marginals agree with the planted ones and are bounded by $2/k$, $k\ge16$, $0<t\le1/2$, $q\ge1/2$, $(q/(1-p)^2)^2\le2$ and the cap feasibility inequalities of Warning II. Take $0\le\varepsilon\le1$ with $\varepsilon P_{\rm cut}\ge4/k$, where $P_{\rm cut}=\log^{10}(k-1)/(k-1)$.

## The raw row

By [SoftCorrection](../../../lean/lean-4.34.1/Response/Regular/SoftCorrection.lean) and [CappedSoftRow](../../../lean/lean-4.34.1/Response/Regular/CappedSoftRow.lean), for any set $S$,
$$
 \sum_{b\in S}|m_b-y_b|\le 3\sqrt{y(S)}\sqrt e+2\varepsilon e.
$$
For soft inputs the capped correction uses $J_{ab}r_a\le4/k$. For hard inputs the mixed tilt lies in $[1/2,3/2]$ and contracts the square-root difference. Sum by Cauchy–Schwarz. To bound the normalizer, remove the two wildcard lines and the two lines matching a coordinate of $a$. These remove at most $8/k$ of the $r$-mass. On what remains $J_{ab}\ge q^2\ge1/4$ and $m_b\ge y_b/2$, so $\sum m\ge1/16$ by [HardNormalizer](../../../lean/lean-4.34.1/Response/Regular/HardNormalizer.lean).

## Coordinate lines

For a line $S=\{b:b_i=j\}$ the fixed marginals imply $y(S),P(S)\le4/k$. The difference $y(S)-P(S)$ is a sum of a kernel row against a vector of total mass zero, multiplied by the kernel entry of the fixed coordinate. The wildcard and at most one matching colour survive subtraction of the constant term. Thus
$$
 |y(S)-P(S)|\le4\sqrt D,\qquad \sum_b |y_b-P_b|\le4k\sqrt D.
$$
The second bound only uses Cauchy–Schwarz on all $(k+1)^2$ entries. See [LineResponse](../../../lean/lean-4.34.1/Response/Regular/LineResponse.lean) and [TensorLines](../../../lean/lean-4.34.1/Response/Regular/TensorLines.lean).

Since $e\le3$ and $\sum y\le2$, the sum of the two full variation estimates is at most $14kzV$. This bounds $|\sum m-1|$. In the line estimate the latter error is multiplied by $P(S)$ before division by the normalizer. [NormalizedLine](../../../lean/lean-4.34.1/Response/Regular/NormalizedLine.lean) and [SoftLines](../../../lean/lean-4.34.1/Response/Regular/SoftLines.lean) give
$$
 \sum_b|v_b|\le448kzV,\qquad
 \left|\sum_{b\in S}v_b\right|\le1056zV+32\varepsilon e.
$$
This estimate allows arbitrary dependence of the two input coordinates under the empirical law.
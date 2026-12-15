# A finite projection proof of small-subgraph conditioning

This supplies the last probabilistic implication in [Warning I, §7](WARNING-REDUCTION.md) on the simple-graph law. The proof uses an inverse likelihood moment and only finitely many cycle counts at a time.

## The input after conditioning on simplicity

Use the cycle means $\lambda_j$ and traces of Warning I and put $u_j=a_j-b_j$. Work with the law of the pairing conditioned to be simple. At fixed labelled graph every vertex can independently assign its $d$ named sockets to its incident edges in $d!$ ways. The resulting graph law is uniform. If a good restriction depends on the socket ordering, average the count over those orderings at fixed graph. This preserves the first and cycle-weighted moments and can only decrease the second moment. Positivity still implies existence of a compatible assignment.

Here is the normalization check for working on that law. In the unconditioned model write
$$
 C'_1=C_1 e^{-\sum_j\lambda_j b_j},\qquad
 C'_2=C_2 e^{-\sum_j\lambda_j(2a_j b_j-b_j^2)}.
$$
The unweighted simplicity probability tends to $\exp(-\lambda_1-\lambda_2)$. Imposing simplicity additionally in the first moment multiplies $C'_1$ by $\exp(-\sum_{j\le2}\lambda_j u_j)$. In the upper bound for the second moment it multiplies $C'_2$ by $\exp(-\sum_{j\le2}\lambda_j u_j^2)$: in the low contribution exclude all cycles through length two, and through any larger fixed cutoff exclude cycles forbidden in either replica. Then increase the cutoff as in Warning I. The non-low contribution is bounded by its unconditioned estimate. Thus after division by the square of the conditional mean, the log of the upper bound changes by
$$
 -\sum_{j\le2}\lambda_j(1+u_j^2-2u_j).
$$
It becomes exactly $\sum_{j\ge3}\lambda_j(u_j-1)^2$. The joint Poisson limits for any fixed list of lengths at least three are unchanged by conditioning the first two counts to be zero, under both laws. All $u_j$ with $j\ge3$ are strictly positive by the hard cycle construction. Also $u_j\to1$ by the summability above since $\lambda_j$ eventually exceeds one. Thus $\inf_{j\ge3}u_j>0$.

## The finite projection theorem

For random variables $Y=Y_n$ on finite probability spaces, suppose the first $m$ count variables have point masses tending, for every fixed $m$, to those of independent Poisson variables with means $r_i\ge0$. Suppose the same point masses weighted by $Y$ tend to those for independent Poisson variables with means $r_i a_i$, where $a_i\ge\kappa>0$. Finally suppose
$$
 V=\sum_{i\ge0}r_i(a_i-1)^2<\infty,\qquad
 \limsup_n\mathbb E Y^2\le e^V.
$$
Then $\Pr(Y=0)\to0$. The index $i$ stands for cycle length $j=i+3$ here, $r_i=\lambda_j$, $a_i=u_j$. Take $Y$ to be the restricted count divided by its mean on simple graphs.

For $m$ fixed let $P,Q$ be the two limiting point mass functions, and
$$
 L(x)=\prod_{i<m} e^{r_i(1-a_i)}a_i^{x_i}.
$$
Thus $Q=PL$. For a finite box $B$ of count vectors let $P_n(x), Q_n(x)$ be the unweighted and weighted masses. For any $t>0$ we have
$$
 t^2\Pr(Y=0)+\sum_{x\in B}
 \left[2L(x)Q_n(x)+(t^2-t^3/L(x)-L(x)^2)P_n(x)\right]
 \le t^2+\mathbb E Y^2.
$$
Outside the box this is immediate. Inside, the difference between right and left, pointwise, is
$(Y-L)^2+t^3/L-t^2{\bf1}_{Y=0}$.
For $Y=0$, either $L\ge t$ or $t^3/L\ge t^2$, so the difference is always nonnegative.

Pass first to the limit superior in $n$, then increase the box. Direct expansion of the exponential series gives
$$
 \mathbb E_P L^2=e^{V_m},\qquad
 \mathbb E_P L^{-1}=\exp\!\left(\sum_{i<m}r_i(a_i-1)^2/a_i\right)
 \le e^{V/\kappa},
$$
where $V_m$ is the partial sum defining $V$. Hence
$$
 t^2\limsup_n \Pr(Y=0)\le e^V-e^{V_m}+t^3e^{V/\kappa}.
$$
Send $m$ to infinity and then $t$ to zero. This proves the assertion.

[Poisson](../../../lean/lean-4.34.1/Response/Regular/Poisson.lean), [Projection](../../../lean/lean-4.34.1/Response/Regular/Projection.lean) and [Conditioning](../../../lean/lean-4.34.1/Response/Regular/Conditioning.lean) prove this theorem, including the box limits, for an arbitrary filter of admissible sizes. [Lower](../../../lean/lean-4.34.1/Response/Regular/Lower.lean) combines it with the deterministic forest extension on the actual uniform graph space. The preceding calculation of the inputs under simplicity, the tilted Poisson limits and the second-moment estimates supplying them remain mathematical arguments in the paper.
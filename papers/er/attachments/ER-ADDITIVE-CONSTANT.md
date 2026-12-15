# Appendix A. Entropy under Poisson degree bias

We record the comparison used in [ER III](ER-PRUNING.md). Write $m=k-1$, $L=\log m$, $d=(2k-1)\log k+O(1)$ and $f_j=e^{-d}d^j/j!$. The $x^j$ are probability vectors of length $k$ conditional on vertex degree $j$. The corresponding distribution at a uniformly chosen edge end uses weights $jf_j/d$. Here $U_k$ is uniform and $D$ denotes relative entropy with natural logarithms. We retain the numbering of the estimates used in ER III.

For (14) we only need a bounded vector $\sigma$ which vanishes on a maximum coordinate. In the application (11), it is zero everywhere unless $u=1-\max_i x_i\le16/m$, in which case its value off the maximum is $-\log 4+O(L/m)$.

## 4. The variable-degree price

This is the step where simply substituting the mean degree in a regular-graph argument would fail. Fix one row or column of the overlap matrix. Thus
$x=\sum_j f_j(j/d)x^j$. We claim
$$
 \sum_j f_j[-D(x^j\|U_k)+x^j\cdot\sigma]
 \le -D(x\|U_k)+x\cdot\sigma+\mathcal R(x,\sigma;h), \tag{12}
$$
where for any scalar $h$ one may take
$$
 \mathcal R(x,\sigma;h)
 =\sum_i x_i\left[\exp\{d(e^{w_i/d}-1-w_i/d)\}-1\right],
 \qquad w_i=\log x_i-\sigma_i-h. \tag{13}
$$
For positive coordinates test the entropy by $\sigma_i+(j/d)(\log x_i-\sigma_i)$. After summing over $j$, the linear term has the **socket** law $x$, leaving the error
$\sum_j f_j\log\sum_i x_i\exp[(j/d-1)w_i]$ since $\mathbb E J=d$. Use $\log v\le v-1$ and the Poisson generating function. For $x_i=0$, positive $j$ put no mass there; at $j=0$ the test is simply $\sigma_i$. In (13) take the continuous summand limit $e^{\sigma_i+h-d}$, exactly accounting for degree zero.

Here are the bounds needed, uniform in the line:
$$
 \begin{array}{ll}
 \max x_i\le1/3,\ \sigma=0,\ h=-\log k:
 &\mathcal R\le O(1/k)\,D(x\|U_k),\\
 \max x_i=1-u\ge1/3,\ \sigma\text{ as in (11)},\ h=0:
 &\mathcal R\le O(uL/m)+O(L/m^2).
 \end{array} \tag{14}
$$
For detail, set $g_d(z)=\exp(d(z^{1/d}-1))-z$ for $z\ge0$, so each summand is $e^{h+\sigma_i}g_d(x_i e^{-h-\sigma_i})$. For $z=e^{-v}$, $0\le v\le d$, the inequality $0\le d(e^{-v/d}-1)+v\le v^2/(2d)$ gives $g_d(z)\le e^{-v/2}v^2/(2d)$, and for $v>d$ it is bounded by $e^{-d/2}$. Hence for $0\le z\le1$, $g_d(z)\le O(1/d)(z\log z-z+1)$, using the quadratic zero of the bracket at one. For $1\le z\le k$, Taylor's theorem gives $g_d(z)\le O(1/d)z\log^2 z\le O(\log k/d)(z\log z-z+1)$. This proves the first bound in (14).

For the second, put $h=0$. The maximum coordinate has $\sigma_i=0$ and contributes $O(u^2/d)$ since $u\le2/3$. Elsewhere, if $x_i\ge m^{-4}$ then $|w_i|=O(L)$ and each summand is at most $O(x_i L^2/d)$. If $x_i<m^{-4}$ it is $O(m^{-4})$ by monotonicity of the exponential term in $g_d$ and bounded $\sigma_i$. Summing proves the second bound. In particular at a near-copy overlap the cost is **not** of order $L/m$: it is only $O(L/m^2)$. Taking a single common centring across different lines would obscure this.

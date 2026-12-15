# Moving probabilities and the loss in the exponential rate

Let $k\to\infty$, $d/k-2\log k\to0$, and $0\le k(1-kp)\le2$. This band contains [the whole fixed-point bracket](WINDOW.md). The argument does not require $k(1-kp)$ to converge. Write
$$
 q=1-kp^2,\quad
 \Sigma=\log Z_d-\tfrac d2\log q,\quad
 s_*=\log k+\tfrac d2\log((k-1)/k),\quad
 c=(2k-1)\log k-d.
$$
The following are limits along **every** such family:
$$
 kZ_d\to1,\qquad k^2Y_d\to\tfrac12,\qquad
 k(\Sigma-s_*)\to-\tfrac12,\qquad
 k\Sigma-\tfrac12(c-1)\to0.
$$
The same occupancy limits apply with $d$ replaced by $d-1$, giving $k(1-kp)\to1/2$ at the fixed point.

For each fixed $a$, $k^{2a}(1-ap)^d\to1$ by the logarithmic bounds in [Decay](../../../lean/lean-4.34.1/Response/Regular/Decay.lean). [Band](../../../lean/lean-4.34.1/Response/Regular/Band.lean) adds the third-order upper bound $Z_d\le T_1-T_2+T_3$ to the positive recursion comparison. It follows that $k^2(T_1-Z_d)\to1/2$, with $kT_1\to1$. See [Moving](../../../lean/lean-4.34.1/Response/Regular/Moving.lean) for the limits. The usual two-sided bounds for the logarithm give $k\log(T_1/Z_d)\to1/2$.

The remaining cancellation is exact:
$$
 (1-p)^2-q(1-1/k)=(1-kp)^2/k .
$$
Thus
$$
 \Sigma-s_*=\tfrac d2\log\frac{(1-p)^2}{q(1-1/k)}
                  -\log\frac{T_1}{Z_d}.
$$
For $k\ge2$ with $0\le p\le1/k$, the first logarithm lies between zero and $16/k^3$ in the band. Since $d/k^2\to0$, [Loss](../../../lean/lean-4.34.1/Response/Regular/Loss.lean) and [Rate](../../../lean/lean-4.34.1/Response/Regular/Rate.lean) give the rate shift. Finally the two-term series for $\log(1-1/k)$ gives
$$
 |k s_*-c/2+(d/k-2\log k)/4|\le d/k^2.
$$
This proves the last limit in [Expansion](../../../lean/lean-4.34.1/Response/Regular/Expansion.lean). These asymptotics do not determine the sign when $c$ is close to one. The strict sign test there uses the exact recurrence.
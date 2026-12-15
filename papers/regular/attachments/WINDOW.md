# The warning equation throughout a logarithmic window

The fixed-point part of the integer test admits a uniform proof by discrete recursions. Let $k$ be the number of colours, $n=d-1$ the input count and
$$
 p_c=\frac{1-c/(k-1)}k.
$$
Then $p_{3/5}$ and $p_{2/5}$ are the low and high endpoints for the hard-colour probability $p$. The corresponding wildcard probabilities are in the reverse order.

**Theorem.** For every fixed real $C$, for all sufficiently large integers $k$ and **every** integer $d\ge3$ with
$$
 |d-1-2k\log k|\le C\log k,
$$
there is exactly one $p$ in the indicated interval with $Z_n>0$ and $1-kp=Y_n/Z_n$. At this point $Z_d^2\ne(1-kp^2)^d$.

**Proof.** First take any family with $k\to\infty$ and $n/k-2\log k\to0$. For each fixed $c$ and $a=1,2,3$ one has
$$
 k^{2a}(1-a p_c)^n\longrightarrow1.
$$
In detail, with $x=a p_c$ the quantities $kx-a$ and $x$ both become negligible after multiplication by $\log k$. Thus $A=2a\log k-nx$ tends to zero. The logarithm of the left side lies between
$(A-2a x\log k)/(1-x)$ and $A$, by the bounds $-x/(1-x)\le\log(1-x)\le-x$. This is [avoid_limit](../../../lean/lean-4.34.1/Response/Regular/Decay.lean).

Use the terms of [the bracket test](BRACKET.md). The preceding limits give
$$
 kT_1(p_c)\to1,\qquad k^2T_2(p_c)\to\tfrac12,\qquad k^2T_3(p_c)\to0.
$$
Moreover $k(1-kp_c)\to c$ and $k(k-1)n(1-2p_c)^{n-1}\to0$, since $n/k^2\to0$. See [Endpoint](../../../lean/lean-4.34.1/Response/Regular/Endpoint.lean). Multiplying the bracket inequalities by $k^2$ reduces the limiting comparisons to $1/2<3/5$ and $2/5<1/2$. Multiplying the [uniqueness inequality](SPEED.md) by $k$ gives $0<1$ in the limit. This proves the fixed-point assertion.

For uniformity, [Critical](../../../lean/lean-4.34.1/Response/Regular/Critical.lean) applies the argument to the filter on all pairs $(k,n)$ in the prescribed window with $k\to\infty$. The error is bounded by $C\log k/k$ there. No sequence of rounded degrees has to be selected. Finally apply the [strict arithmetic test](ARITHMETIC.md), since the lower endpoint is positive. See [window_sign](../../../lean/lean-4.34.1/Response/Regular/Window.lean).

This proves existence, uniqueness and exclusion of the zero sign in the recurrence formulation. Identification of the sign with the limiting colourability probability is a separate part of the main problem.
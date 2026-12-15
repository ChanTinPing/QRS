# The first variation without differentiating an infinite product

This note supplies a direct argument for [ER I, §2](ER-OPTIMIZER.md) and describes the corresponding Lean files. All distributions below range over the whole interval $[0,1]$.

## Remove one input

At degree $j+1$ delete the input at position $i$. For the remaining $j$ independent letters, write $B$ for the conditional probability that at least two colours are missing given that at least one is missing. For a distribution $R$ let

$$
L_R(b)=\int -\log\left(1-\frac{(1-b)(1-v)}k\right)\,dR(v).
$$

The expected log vertex weight with the original input at $i$ equals the expected log weight of the shorter list minus $\mathbb E L_{R_i}(B)$. This works for different laws at different positions. The identity is [split_vertex](../../../lean/lean-4.34.1/Response/ER/Variation.lean). It follows from [the exact multiplier](../../../lean/lean-4.34.1/Response/ER/Star.lean), after [inclusion–exclusion](../../../lean/lean-4.34.1/Response/ER/Inclusion.lean) allows us to move any position to the front.

## A telescoping difference

Fix $P,Q$ and put $P_t=(1-t)P+tQ$. Replace the input laws by $P_t$ one position at a time, starting from $P$. At position $i$, all earlier inputs have law $P_t$, and the later ones still have law $P$. Delete position $i$ to define $B_i(t)$ in this background. Then the exact change of the expected log vertex weight at degree $j+1$ is $t D_j(t)$ with

$$
D_j(t)=\sum_{i=1}^{j+1}\mathbb E\left[L_P(B_i(t))-L_Q(B_i(t))\right].
$$

Each summand is continuous in $t$ and has absolute value at most $2|\log(1-1/k)|$, independently of $j$. This uniform bound comes from removing the input **before** bounding either term. The [finite telescope](../../../lean/lean-4.34.1/Response/ER/Telescope.lean) therefore needs just the first Poisson moment. In particular the Poisson average of $D_j(t)$, weighted by the mass of $j+1$, is continuous down to zero. The term at degree zero never changes.

## At a minimum

Write $E(R,S)=\int L_S\,dR$. At zero every background consists of independent inputs with law $P$. Use $(j+1)\Pr(D=j+1)=d\Pr(D=j)$ to obtain the continuous extension of the vertex difference quotient at zero,

$$
d\left[E(T_dP,P)-E(T_dP,Q)\right].
$$

The edge term in the functional is $dE(P,P)/2$. Its difference quotient at zero contributes $d[E(P,Q)-E(P,P)]$. Now choose $Q=T_dP$. The two terms add to

$$
-d\left[E(P,P)+E(Q,Q)-2E(P,Q)\right].
$$

At a minimizer this value must be nonnegative by continuity from positive $t$. The [strict kernel inequality](../../../lean/lean-4.34.1/Response/ER/Kernel.lean) forces $P=Q$ when $d>0$. This identifies every minimizing law as a fixed point. Selecting the relevant fixed point and proving graph colourability require additional estimates.

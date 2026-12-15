# Natural terminal four-cycles and the exact-edge-count obstruction

This note details the estimates used in Section 2 of the manuscript. The analytic argument and its formal verification are at different stages.

## Main statement

Let $P_n$ be the law of the greedy terminal graph from $K_n$,
obtained by repeatedly deleting all three edges of a uniformly
chosen remaining triangle. Write $M=e(G)$,
$\widehat q=M/\binom n2$, $N_4=(n)_4/8$, and
$$
   T_{\widehat q}(G)
       =\sum_{\text{unoriented simple four-cycles }C}
             \prod_{uv\in E(C)}(A_{uv}-\widehat q).
$$
The proof below gives
$$
    \frac{T_{\widehat q}(G_*)}{N_4\widehat q^{\,5}}
                           \ \xrightarrow{\mathbb P}\ \frac83.   \tag{1}
$$
Take the ratio to be zero if its denominator vanishes.
The center is the **observed density of the same terminal graph** and
the scale is $n^{3/2}$, not the $n^2$ leading raw four-cycle count.

For feasible $m$, let $U_{n,m}$ be the uniform labelled
triangle-free graph with $m$ edges and
$d_v\equiv n-1\pmod2$ for all $v$. Require
$m\equiv\binom n2\pmod3$ and use only nonempty fibers.
For **any** sequence of probability weights $w_{n,m}$,
$$
    d_{\rm TV}\!\left(P_n,\ \sum_m w_{n,m}U_{n,m}\right)\longrightarrow1 .
                                                               \tag{2}
$$
This includes the comparison that first draws $M$ from the true
law and then samples uniformly from exactly that observed fiber.
In that case TV is exactly the mean, over the true $M$, of
$d_{\rm TV}(P_n(\,\cdot\mid M),U_{n,M})$, because the fibers are
disjoint and the weights coincide. Hence the conditional distances
also tend to 1 in probability over the true edge count. The result
does not exclude every nonuniformly weighted three-condition model
and does not identify the entire terminal law.

## Short proof dependency

Choose a deterministic accepted-step polynomial thin cut $H$ with
density $p=n^{-1/2+\epsilon+o(1)}$, $h=np^2$, then give each live
triangle an independent uniform continuation priority. This is
the same actual handoff for all comparisons below. Put
$p_*=(2n)^{-1/2}$ and $b_n=N_4p_*^5$.

1. **The private predictor does not contribute at scale $b_n$.**
   The thick weighted-Gram start and actual synchronized-gate drift
   split bound the signed C4 of the independent-occurrence cavity
   predictor by $o_{\mathbb P}(n^{3/2})$ at the polynomial handoff.
   The last repeated-sector contribution, and the combined prefix,
   are fixed in 5169f5fc and its audit.
   The signed maximum three-path derivative needed later is
   $O(\mathrm{polylog}(n)\sqrt n/\sqrt h)$, in
   [5fa8862c](TRUE-C4-SYNCHRONOUS-GATE-DYNAMIC-BRIDGE.md).

2. **Internal restoration is an explicit local contribution.**
   On each four-cycle's four labels first suppress the internal
   triangle types, then restore the actual shared internal clocks.
   The one-diagonal protected lifetime formula gives the leading
   restoration $8/3$ in units $b_n$, first at the level of the
   response [3e4a1d5a](TRUE-CENTERED-FOUR-CYCLE-INTERNAL-GATES.md)
   and then conditionally concentrated at the same polynomial cut.
   The audited 7b412fcb decomposition
   includes the remaining genuine conditional fluctuation and
   actual-density replacement and reduces the outside correction
   to adjacent two-root covariance and single-root marginal
   response. Two-extra sectors and other internal terms are
   negligible at $b_n$.

3. **The true adjacent pair correction cancels.** The complete
   clean adjacent geometry is a path in one anchor link. Its
   raw-coordinate covariance telescope keeps the signs; the
   compensated marked two-extra count and the polynomial depth
   repair compare it to the effective path terms. The negative
   ordered link evolution makes their signed sum
   $O(\mathrm{polylog}(n)n^{3/2}/\sqrt h)=o(n^{3/2})$.
   See the 397ef0f1 + 13f6eb08 audit.

4. **The true single-root correction cancels.** The exact
   physical marginal evolution uses the probability of all
   three triangle resources surviving with that triangle type
   globally disabled. The single-gate identity reduces the
   corresponding private/physical difference to linear
   transport and to connected three-root source terms, without
   accumulating a gate history. Nonlinear distinct-root products
   have absolute budget $O(n\,\mathrm{polylog}(n))$ after the
   triangle averaging c70545a5 audit.
   The last comparison [d36ef907](NATURAL-C4-ACTUAL-DISABLED-TRIANGLE-TRANSFER.md)
   matches the genuinely connected source to one-extra terms:
   a two-colour link path plus a passive independent root, or a
   tetrahedral core with its planted face disabled. Two active
   raw-coordinate derivatives own the marked paths; the third
   passive query is retained for the comparison. The whole
   preplanted core and any second diagnostic extra are in the
   same annealed spread template. The signed equal-time and
   absolute mixed-time estimates, including the early window,
   drive a physical marginal error of size
   $O_{\mathbb P}(n\,\mathrm{polylog}(n))$ in $\ell^1$.
   Pairing with the three-path derivative makes the remaining
   $J_{\rm self}$ negligible at $b_n$.

Consequently, after the density-replacement step already part of
the decomposition, $T_{\widehat q}(G_*)/b_n\to8/3$.
The known edge-density law gives $\widehat q/p_*\to1$,
hence (1).

## Why the comparison is with *any* edge-count calibration

The [color switching calculation](EXACT-M-COLOR-SWITCH-FOUR-CYCLE-BRIDGE.md)
explains the constant $2$ under an assumed TV approximation. That
implication alone cannot show TV tending to one. For full separation use
the common mass of the true and size-matched laws as in [Section 2 of
the manuscript](../../triangle-removal.pdf#page=3).
The [window bound](../../../../lean/lean-4.19.0/Sources/BookPrivateCavitySameMStaticObservedNativeTV.lean)
and the [two error estimates](../../../../lean/lean-4.19.0/Sources/TerminalDegreeLateEnergyThinSameMOne.lean)
give
$$
 \sum_G\min\{P_n(G),Q_n^*(G)\}
 \le P_n\!\left(\left|\frac{T_{\widehat q}}{N_4\widehat q^5}-\frac83\right|
          \ge\frac14\right)+o(1),
 \qquad Q_n^*=\sum_m P_n(M=m)U_{n,m}.
$$
The color error is measured against the common mass. The bias error is
measured against $P_n$. When neither occurs the ratio lies within $1/4$
of $2$, which is disjoint from the open $1/4$ window around $8/3$.
Thus (1) gives vanishing overlap for $Q_n^*$.

For any other mixture $Q_n$, [reweight the fibers](../../../../lean/lean-4.19.0/Sources/SameMFiberReweighting.lean)
at threshold $K\ge1$. The overlap on the sizes with
$w_{n,m}\le K P_n(M=m)$ is bounded by $K$ times the matched overlap.
The remaining sizes have total true mass at most $1/K$. Sending $n$
to infinity and then $K$ to infinity gives (2). No convergence assertion
on each individual static fiber enters the proof.

## Optional spectral reading on the true graph

For $B=A-\widehat q(J-I)$, $D=2M/n$, and
$V=n^{-1}\sum_x(d_x-D)^2$, the closed-walk identity is
$$
 \operatorname{tr}B^4
   =8T_{\widehat q}
    +2nD^2(1-\widehat q)^2+2n(1-2\widehat q)^2V
    -n(n-1)[\widehat q(1-\widehat q)^4+
                           (1-\widehat q)\widehat q^4].
$$
It follows by subtracting the two opposite-vertex backtrack
patterns and adding their intersection once. Along with the
already audited true $V/D\to2/3$, (1) implies
$(\operatorname{tr}B^4-2nD^2)/(nD)\to-1$ in probability.
This is another presentation of the true-graph result, not an
additional unconditional exact-fiber spectral theorem.

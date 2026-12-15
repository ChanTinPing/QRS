# Residual cycles beyond a fixed cutoff

The [checked result](../../../lean/lean-4.34.1/Response/Regular/ResidualCycleLoss.lean) works in the same regime as [the block estimate](BLOCK-SIZES.md). A short obstruction at cutoff $J>0$ is a nonempty set of fewer than $J$ directed residual sockets in which every member has a nonbacktracking predecessor from that set. Following predecessors until a repeat shows why this is a finite-length condition. In the other direction the sockets on a nonbacktracking closed walk shorter than $J$ give such a set.

Discard messages with at least one exposed vertex and **no** short obstruction. The relative loss in the typed first moment is at most
$$
 \frac{k(4d+4)}{J}.
$$
Thus the residual forest condition has been reduced, up to a uniform error vanishing as $J\to\infty$ at fixed $k,d$, to the absence of short obstructions. This bound does not give the probability that the short obstructions are absent.

## Deterministic part

Continue with the regions and branches in [the component argument](BLOCK-SIZES.md). Call an active directed socket cyclic when its own site is in its branch, so there is a return route after removing its paired edge. Loops are included.

If there are no cyclic sockets, the [branch size strictly decreases](../../../lean/lean-4.34.1/Response/Regular/SelfShrink.lean) along every active nonbacktracking step $i,j$. Indeed, the branch of $j$ omits its own site and also the source of $i$, since the edge $i$ would otherwise reach the site of $j$. Its routes therefore avoid the edge $i$. The whole branch lies in that of $i$, which additionally contains the site of $j$. A nonempty set with an internal predecessor for each member would contradict strict decrease after reversing the sockets and choosing a minimum branch. This applies in particular to the support witnessing exposure.

Each cyclic socket $i$ has a [cyclic nonbacktracking successor](../../../lean/lean-4.34.1/Response/Regular/SelfCycle.lean). A loop succeeds itself. Otherwise apply the region cover after deleting the pair of $i$. The first branch $j$ covering the original site returns to that site without using either pair. Following the edge $i$ then reaches the site of $j$, as required. Reversing all cyclic sockets gives a supported set of residual sockets. In the absence of a short obstruction, [exposure now implies](../../../lean/lean-4.34.1/Response/Regular/SelfSupported.lean) at least $J$ cyclic sockets.

## Target-specific recursion

Let $M$ be the size of the double-wild class, and use the previously verified weights $1\le w_i\le k$ and contraction. Fix a target vertex $v$. With $U$ sockets left and $M+4L\le2|U|$, the [branch bound](../../../lean/lean-4.34.1/Response/Regular/SelfTargetBound.lean) for reaching $v$ is
$$
  w_i(4d/M+2^{-L}).
$$
Indeed, the origin contributes at most $d/(|U|-1)\le 2d/M$ at a positive recursion depth. The continuation pays at most half the preceding coefficient by the same contraction. At depth zero use the trivial bound one.

Now take $U$ to be the original class and $L=\lfloor M/4\rfloor$. Use each socket's own site for the target. Since $M2^{-L}\le4$, the expected number of cyclic sockets is [at most](../../../lean/lean-4.34.1/Response/Regular/SelfCycleMean.lean) $k(4d+4)$. An empty class has no cyclic sockets. Markov's inequality and disintegration over the type give the asserted bound. This proof uses neither a cycle trace estimate nor an asymptotic approximation for a long list of specified pairs.
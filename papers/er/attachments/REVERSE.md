# Suppressing reverse information in a colouring report

Consider the marked Poisson tree of [ER II](ER-LOCAL.md). The posterior method needs a report generated in one half of the tree to depend, asymptotically, only on that bare half and its outgoing letter. There are two different channels of transmission. This note gives a finite comparison and a path estimate. The transfer from a finite graph to this tree experiment is outside the statement.

## A determinant estimate for a hidden branch

The forward scalar is $x$, the reverse scalar $y$. Put
$$
 F(x,y)=(1-(1-x)(1-y)/k)^{-1},\qquad
 D(x,t;y,z)=F(x,y)F(t,z)-F(t,y)F(x,z).
$$
For $k\ge2$ these kernels take values $1\le F\le2$. Clearing denominators gives the identity
$$
 D(x,t;y,z)=\frac{(x-t)(y-z)}{k}
 F(x,y) F(t,y) F(x,z) F(t,z).
$$
In particular $|D|\le 8|x-t||y-z|$. If $w$ takes values in $[0,1]$ and is 1-Lipschitz, then
$$
 |w(y)D(x,t;y,z)-w(v)D(x,t;v,z)|\le88|x-t||y-v|.       \tag{1}
$$
For a direct check, multiply the difference of the two unweighted determinants by $F(x,v)$. The result is $F(x,z)D(x,t;y,v)+(F(x,y)-F(x,v))D(x,t;v,z)$. Use the determinant bound also at $t=1$ to bound the change of $F$.

Let $\mu$ be the forward cavity experiment, $X$ its scalar, $T$ an independent copy of $X$. Let $(Y,V)$ be any coupling of two reverse scalar laws independent of this experiment. Put
$$
 r(x)=E[w(Y)F(x,Y)],\qquad s(x)=E[w(V)F(x,V)].
$$
For $Ew(V)>0$,
$$
 E_\mu\left|r(X)-\frac{E_\mu r(X)}{E_\mu s(X)}s(X)\right|
 \le 88 E|X-T|\,E|Y-V|.                                  \tag{2}
$$
Indeed compare the cross product $r(x)s(t)-r(t)s(x)$ against $s(x)s(t)-s(t)s(x)=0$. Introduce an independent copy $z$ of $V$ for the second factor. Apply (1) and integrate with weight $w(z)$. The upper bound has a factor $Ew(V)$, at most $E_\mu s(X)$. Integrating in $t$, taking the absolute value by the triangle inequality, then integrating in $x$ gives (2). The left side equals twice the total variation between the normalized forward experiments times the original mass $E_\mu r(X)$ whenever that mass is positive. Thus the bound never divides by an assumed minimum probability for a specified letter.

[Determinant](../../../lean/lean-4.34.1/Response/ER/Determinant.lean), [weighted change](../../../lean/lean-4.34.1/Response/ER/DetChange.lean) and [the final comparison](../../../lean/lean-4.34.1/Response/ER/ReversePrice.lean) give the Lean proof for arbitrary finite distributions. The integral proof above uses only bounded kernels.

## Application to bare histories

At depth $h$ use the edge symbol consisting of both depth-$h$ bare halves and both letters. Use exact marginal star records, continued by the conditional law given the shared symbol. A report at an open socket is the posterior of its symbol given the type, position and the other incident reports, with those reports drawn independently conditional on the star record. Suppose that iterating this reporting rule leaves its conditional kernels unchanged. Then the outgoing bare label is known from the report, by induction on the depth, using the deterministic shifts of the child labels.

Conditional on the forward label and outgoing letter $i$, start with the forward **cavity** law, including the exact forward scalar. If the incoming letter is $j$ and the reverse bare label fixes a conditional law of $Y$, the additional density for the exact transition is proportional to $r(X)$, with $w(y)=\vartheta_y(j)$. Indeed (1) of ER II cancels the outgoing letter law and leaves $w(y)F(x,y)$ and the compatibility indicator. The last is constant on the specified compatible pair. All these letter weights satisfy (1) above.

Conceal the initial reverse label, retaining its letter. At a step $r<h$ into the forward half the concealed part is a specified descendant of the reverse label at distance $r$. Replace the law of $Y$ by that of $V$ obtained by resampling that descendant from its ordinary unmarked law while retaining all other bare subtrees. Given the original truncation, this couples the original conditional law with the conditional law knowing only the unconcealed part. A positive original letter mass implies positive comparison mass by conditioning on countable labels. Reverse letters and shifted histories are computed with the original deterministic rules. After $h$ steps the concealed label is no longer in any frontier symbol.

Compare the report distributions by summing the transition errors along paths under the original process. For this sum, reverse each path. Under the socket law each successive choice of a distinct outgoing slot has the same counting measure as its reverse. At one step the entering symbol mass cancels the denominator in the conditional star law, leaving the joint star law summed over ordered pairs of distinct slots. Iteration gives the path identity. For $r<h$ the reverse path can be listed from the reverse label. Thus integration at its final edge uses the independent bare halves before the letters are sampled. The actual symbol mass relative to those halves and the outgoing cavity letter law is precisely the compatibility indicator times $E_\mu r(X)$, the mass already paid in (2).

The forward factor, averaged under that cavity law, tends to zero by conditional approximation of $X$ by its depth-$h$ label, also when the outgoing letter is known. The sum of the reverse factors over paths of length $r$ is bounded by $\rho^r$ for a fixed $\rho<1$ at large $k$. This is the marked-input estimate in [ER I](ER-OPTIMIZER.md), (15), iterated upwards, using independent unaffected siblings and the Poisson factorial identity for the chosen child. At distance zero use $|Y-V|\le1$. The sum over the $k+1$ reverse letters is harmless at fixed $k$. Consequently (2) bounds the total error by a constant depending on $k$ times the vanishing forward factor. This argument compares output distributions even if the frontier kernels read the labels exactly.

## The reverse letter itself

It suffices to compare a compatible hard reverse letter $b$ with a wildcard. For this comparison use the same starting reverse half. A common comparison law for that half is the ordinary one tilted by $E[\vartheta_Y(b)\vartheta_Y(*)\mid\text{label}]$. Its normalization is positive, since the Poisson list has positive probability of producing a scalar strictly between zero and one. The product with the forward cavity law restricted to compatible outgoing letters is dominated by a fixed multiple of each starting edge law, since $F\ge1$. Conversely $F\le2$ controls the forward marginals. The preceding bare-label bound therefore permits this choice of common law.

First unroll just a fixed distance $R$. In this finite window the transition can be replaced by the cavity law with conditional error tending to zero as $h\to\infty$. Indeed the oscillation of $r(X)$ costs at most $8E|X-T|$ by the same determinant estimate at $t=1$, and the original mass again cancels normalization. Path reversal at each of the finitely many distances now costs only the finite expected number of paths. Couple the resulting two experiments with identical child inputs. All outward labels coincide. The letter change matters only if transmitted to distance $R$. The finite-window law tends to the true marked tree, by the successive conditioning argument of ER II §4.

Along any transmitting path at each vertex omit the two path slots. The remaining external letters must miss **exactly two** colours, one of them the hard letter being changed. Indeed missing just that hard colour would invalidate one experiment, and missing at least three leaves both outputs soft. With two missing colours the change at the next edge is between the wildcard and the other missing colour. Both experiments remain legal since the continuation agrees on the incoming letter and both outputs are compatible with it.

There are at most $k$ choices for the new colour at each step. Given each missing pair, the backwards output there is either a wildcard or one of its two colours. In the true tree the internal factors left by the star-to-port cancellation are at most one, with at most $(1-1/k)^{-2}$ for the two omitted slots in the normalization. [ER III §1](ER-PRUNING.md) (3) bounds the cost of two specified missing colours in the exterior by $O(k^{-3})$. The Poisson path choice costs $d$ at each step. Endpoint constants can depend on $k$ and the final incoming letter has at most $k+1$ choices. Thus the expected number of transmitting paths is at most $C_k(Cd/k^2)^R$, tending to zero. Taking $h\to\infty$ first and then $R\to\infty$ removes the reverse letter.

This is a tree argument. A separate observation calculation is needed to obtain the fixed reporting rule and the correct vertex and edge sampling weights from planted graphs.

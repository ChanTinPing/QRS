# Residual component sizes by deleting one pair

This gives the component-size part of [Warning I §4](WARNING-REDUCTION.md) without a path count or a neighbourhood limit. The [Lean result](../../../lean/lean-4.34.1/Response/Regular/ResidualBlockLoss.lean) uses the same fixed input and window as [the isolation bound](ISOLATION.md). Fix $\eta\le1$ and the exact incoming type. For all sufficiently large $k$ and all $N>0$, the fraction of the typed first moment lost by requiring a stable labelling $g$ with
$$
  \sum_v|\{w:g(w)=g(v)\}|\le s
$$
is at most $K N/s$ for each $s>0$. Here
$$
  K=1+dk(2+4/B),\qquad B=d e^{-\eta}(1-kp)^2/q>0.
$$
In particular this verifies the size condition for every fixed positive linear tolerance $t=\tau N$ in [the balanced extension argument](TWIN.md), by taking $s=t^2/(2k)$. No forest assumption is used in this estimate.

## A finite matching estimate

Let $Q$ have $M$ sockets, each with a site, and suppose the matching $r$ on $Q$ has the swap symmetry of [SelfClass](../../../lean/lean-4.34.1/Response/Regular/SelfClass.lean). A directed pair $i,j$ is active when a fixed relation $R(i,j)$ holds. Take socket weights $w_i\ge1$ with
$$
 \sum_{j\in Q} {\bf1}_{R(i,j)} \sum_{a\in Q:\,v(a)=v(j)} w_a
 \le (M/4) w_i.
$$
For an available subset $U$ carrying a matching, let the region of a site be the smallest set containing it and closed under active arcs of $U$. For $i\in U$ define its branch to be empty if the pair is inactive. Otherwise take the region of $v(r(i))$ after deleting $i,r(i)$.

The [region cover](../../../lean/lean-4.34.1/Response/Regular/SelfRegion.lean) uses the origin and all its branches. Their union is closed. For an arc leaving the origin its destination belongs to the corresponding branch. For every other arc leaving a given branch its pair was either retained there or removed as the reverse of the first pair, in which case it returns to the origin.

With $N$ sites, each branch has mean size at most
$$
 w_i(2+N2^{-L}),\qquad M+4L\le2|U|.
$$
For $L=0$ this is immediate. Otherwise [pin the mate](../../../lean/lean-4.34.1/Response/Regular/SelfPin.lean) $j$ and delete both endpoints. The remaining sockets retain swap symmetry, and the size hypothesis for $L-1$ still holds. Apply the region cover and the induction bound at $v(j)$. Averaging over the possible mates pays one for the origin and at most
$$
 (2+N2^{-(L-1)}) \frac{M w_i}{4(|U|-1)}\le
 (2+N2^{-(L-1)})w_i/2
$$
for the continuation. This proves [the recursion](../../../lean/lean-4.34.1/Response/Regular/SelfDescend.lean). At $U=Q$, take $L=\lfloor M/4\rfloor$. Since $2^L\ge L+1$ and $M\ge NB$, the mean of the sum of all region sizes is at most
$$
 N+(2+4/B)\sum_i w_i.
$$
For symmetric activation choose one representative for each distinct region. These labels agree across every active pair. The [squared-size bound](../../../lean/lean-4.34.1/Response/Regular/SelfSquares.lean) follows by summing region sizes and using Markov's inequality.

## Checking contraction on every tape

Use double-wild sockets with activation given by intersecting lists, and $w_i$ the list size at $v(i)$. We have $\sum_i w_i\le Ndk$. Charge each possible destination $j$ to every shared colour, and bound the number of outgoing sockets there by the total number of wildcard inputs. It suffices to bound the sum for any one shared colour by $M/4$.

Write $\alpha=1-kp$. For one marked position and one shared colour $c$, a hit requires a wildcard at the position and at least two missing colours including $c$. The list size is at most twice the number of other missing colours. Sum over these other colours. For each fixed other colour the independent weight, including the total number of wildcard inputs, is exactly
$$
 \alpha(1-2p)^n\left(1+\frac{n\alpha}{1-2p}\right).
$$
This follows by marking the wildcard being counted in the product formula. Summing over the $d$ possible first positions, using the relative type error and dividing by $Z_d$, bounds each charge by
$$
 2Nd e^\eta k\alpha(1-2p)^n
 \left(1+\frac{n\alpha}{1-2p}\right)/Z_d.
$$
Divide by $NB/4$. The resulting ratio is bounded by
$$
 8e^2 q\frac{k^4(1-2p)^n}{kZ_d}
 \left(\frac{1}{k(k\alpha)}+\frac{n}{k^2(1-2p)}\right),
$$
which tends to zero uniformly by [the window estimates](../../../lean/lean-4.34.1/Response/Regular/ResidualWeightScale.lean). This proves [the claimed contraction](../../../lean/lean-4.34.1/Response/Regular/ResidualProfileLight.lean). The actual component labels are stable even on exposed edges. Disintegrating over the incoming tape proves the stated loss.

Bounding the sizes does not rule out residual cycles. The probability of the forest event and the short-cycle budget for all pairs are separate requirements.
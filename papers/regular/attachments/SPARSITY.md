# Local sparsity on all sockets

The [checked statement](../../../lean/lean-4.34.1/Response/Regular/ColouredLoss.lean) concerns all edges of the paired graph, as required by the multiplicity argument. It is separate from the [residual cycle bound](RESIDUAL-CYCLES.md), which concerns the double-wild sockets with intersecting lists.

Use the same profile at $k\ge6$ with $p$ in the endpoint interval and $\eta\le1$. For any fixed integer $L$ and all sufficiently large $N$, discard messages on networks for which no set of at most $s>0$ marked sockets meets every nonempty support of size less than $L$ for the nonbacktracking predecessor relation. The relative loss of the typed first moment is at most
$$
 \frac{2 F_{2L}}{\gamma s},\qquad
 \gamma=\frac{1}{200k^2},\qquad F_0=0,\quad F_{j+1}=d+dF_j.
$$
This suffices for a linear budget of arbitrarily small positive density, chosen after $L$. In particular the term $Nd/L$ in the bit estimate can be made small by fixing $L$ large before taking $N$ large.

## Finite recursion

For a socket $i$ and a set $U$ of available sockets, a route of budget $h$ to a target vertex $v$ means that some $A\subseteq U$ of at most $h$ sockets contains $i$ and its branch reaches $v$. Use [the branch definition](BLOCK-SIZES.md) on $A$ with every pair active. Mark every socket returning to its own vertex with budget $2L$, and its reverse.

These [marks hit every required support](../../../lean/lean-4.34.1/Response/Regular/ColouredRoute.lean). Indeed, adjoin the reverses of all sockets in a putative unmarked support. There are fewer than $2L$ sockets in this enlarged set, and there is no cyclic socket in it by construction. Branch sizes then strictly decrease along nonbacktracking steps, contradicting the existence of a predecessor within the support for a member of maximum branch size.

Each socket is labelled by the ordered incoming and outgoing messages. Conditional on the entire incoming tape, names of sockets with the same label can be exchanged. Each occupied label has at least $2M$ sockets, $M=\gamma Nd$, by [the profile bound](../../../lean/lean-4.34.1/Response/Regular/ColouredProfile.lean). On pinning one pair and removing its sockets, this symmetry still holds on the remainder, and the least class size drops by at most two.

Suppose each remaining occupied class has size at least $M+2h$. The [route probability](../../../lean/lean-4.34.1/Response/Regular/ColouredBudget.lean) to a specified vertex is at most $F_h/M$. There is no route for $h=0$. Otherwise expose the first mate. Each destination costs at most $1/M$ by name exchanges, giving at most $d/M$ for a direct hit. For the other possibilities, conditional on the mate, apply the region cover after deleting this pair. There are at most $d$ continuations at the new site, each with budget $h-1$. Averaging proves the recursion.

Take $h=2L$ and $N$ large enough that $4L<M$. Summing over the $Nd$ sockets and adjoining the reverses gives the expected bound $2F_{2L}/\gamma$. Markov's inequality and disintegration over the type prove the claim.
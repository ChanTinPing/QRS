# A positive forest fraction by switching

For each fixed $C$, take $k$ sufficiently large and $d=n+1$ with $|n-2k\log k|\le C\log k$. Use a [fixed input](../../../lean/lean-4.34.1/Response/Regular/StarProfile.lean) $p$ in the endpoint interval and $\eta\le1$. For every exact profile of this precision and all sufficiently large $N$, the [checked theorem](../../../lean/lean-4.34.1/Response/Regular/ForestLower.lean) gives
$$
 \mathbb E Z_{\rm no\ exposure} \ \ge\ c(k,n,p,\eta)\,\mathbb E Z_{\rm all},\qquad c>0,
$$
where both counts use the same empirical type. The proof holds separately for each incoming tape. This is a fixed positive fraction bound. It does not evaluate the limiting forest probability or prove the joint cycle moments needed for sharp conditioning.

## The three costs

Fix the tape. Pairings are sampled as permutations of named sockets subject to matching reversed port labels. Retain the self class $U$ of double-wild sockets with $M=|U|$. Its sites carry lists, and the active pairs are those with intersecting lists. They give exactly the directed residual edges. A socket is cyclic if it is active and its own site is reachable from its mate's site after removing the pair. In particular a loop is cyclic, and the other copy of a parallel edge provides a return route.

Write $X$ for the number of cyclic sockets and $S$ for the sum of residual component sizes over all vertices, counting isolated vertices. Equivalently, $S$ is the sum of squared component sizes. From [the target recursion](RESIDUAL-CYCLES.md) and [the region bound](BLOCK-SIZES.md),
$$
 \mathbb E X\le k(4d+4),\qquad \mathbb E S\le K_0 N,\qquad
 K_0=1+dk(2+4/B),
$$
where $B=d e^{-\eta}(1-kp)^2/q$ and $M\ge NB$.

A reserve orientation is a matched pair directed from a residual-isolated site to another residual-isolated site. The two sites must differ. All lists are nonempty, so a loop would be active. A site need only be isolated for the residual graph. This permits inactive incident edges, including previously changed ones.

Let $s_j$ be the number of sockets in $U$ at the site of $j$. For each active oriented pair charge $s_j$ at its destination $j$ and let $P$ be the sum of charges. The number of sockets at nonisolated sites is at most $P$. The number of orientations failing the reserve test is at most $2P$, since each such orientation or its reverse has a nonisolated source.

The [degree charge](../../../lean/lean-4.34.1/Response/Regular/RepairPenaltyBound.lean) satisfies $\mathbb E P\le M/100$. Here are details of this second use of the contraction estimates. Let $A$ be the bound per vertex in [the isolation proof](ISOLATION.md), and put $\alpha=1-kp$ and
$$
 D = 2d e^\eta k\alpha(1-2p)^n
 \left(1+\frac{n\alpha}{1-2p}\right)/Z_d.
$$
For each colour the number of incident sockets admitting it is at most $NA$. The sum of $s_j$ over those sockets is at most $ND$, even if each term is first multiplied by the size of its list, by [the weighted hit estimate](BLOCK-SIZES.md). Hence $\mathbb E P\le k(NA)(ND)/(M-1)$ by uniform mates and a union over shared colours. The ratio $kA/B$ is bounded, since $k^4(1-2p)^n\to1$, $k\alpha\to1/2$ and $kZ_d\to1$. We also have $D/B\to0$. For large $k$ the uniform scalar check gives $kAD/B^2\le1/400$, which suffices for $M\ge2$.

Put $K=8k(4d+4)$, $H=8K_0$, $\mu=B/4$. Simultaneous Markov bounds show that at least half the consistent permutations have
$$
 X\le K,\qquad S\le HN,\qquad P\le M/4.
$$
Such outcomes have at least $M/2\ge\mu N+4dK$ reserve orientations once $N$ is large.

## Repair and reverse counting

Write $r$ for the current matching. When $X>0$, choose one cyclic socket $i$ deterministically. Write $a=r(i)$. For any reserve orientation $j$ write $b=r(j)$. Exchange the names of $a$ and $j$, conjugating $r$ by that transposition. The two pairs become $i,j$ and $a,b$. All four sockets have the same double-wild label. On the permutation space of consistent matchings this is precisely [a label-preserving switch](../../../lean/lean-4.34.1/Response/Regular/TapeSwitch.lean). It keeps the entire tape fixed, including its type and all multiplicative star weights. It also keeps the count on named permutations, so multiple edges introduce no quotient factors.

The two reserve sites are distinct and disjoint from the cyclic endpoints, which may coincide. They were both isolated in the current residual graph. Each can now acquire at most one active incident edge, ending at an old cyclic endpoint. Inactive incident edges stay inactive because all their sockets and lists are unchanged. Neither orientation of either new pair can be cyclic. To see that no unchanged edge becomes cyclic, collapse each reserve site to the old endpoint to which it is now paired. Every new active edge either projects to an old unchanged edge or collapses to a point. This argument also applies after removing an unchanged edge. Hence a new return route there would give an old return route. In particular $X$ strictly decreases, including when $i,a$ form a loop.

Only the two reserve sites can newly become nonisolated. Removing from the reserve list all orientations touching these two sites in either direction costs at most $4d$. This accounts for every previous modification because the reserve test is repeated on the current graph at each step. No nonisolated site of a previously modified component can be selected. Originally modified sites that are now residual-isolated satisfy the same proof as any other isolated site.

The same collapse bounds $S$ after the switch by $S+4N$. For each starting vertex the new region has size at most two plus the original region size at the projected vertex. Only the two reserve sites change their starting vertex under projection. Each such change costs at most $N$ in the sum.

The old cyclic endpoints are still connected after the switch. Their old return route used neither the removed cyclic edge nor the inactive reserve edge. For a loop the route has length zero. Thus in a fixed output there are at most $d^2 S_{\rm out}$ choices for the ordered pair of old sockets $(i,a)$. It determines $j$ as the current mate of $i$, and undoing the transposition recovers the initial permutation and the reserve orientation. This is the [checked injection](../../../lean/lean-4.34.1/Response/Regular/RepairInject.lean).

## Iteration

Let $G(h,H')$ count consistent permutations with $X\le h$, $S\le H'N$ and at least $\mu N+4dh$ reserve orientations. Let $F$ count all outcomes with $X=0$. Each nonforest outcome in $G(h+1,H')$ has at least $\mu N$ forward choices. Every output lies in $G(h,H'+4)$ and has at most $d^2(H'+4)N$ preimages including the choice. Thus
$$
 G(h+1,H') \le F+\frac{d^2(H'+4)}{\mu}G(h,H'+4),\qquad G(0,H')\le F.
$$
Iterating at $(K,H)$ gives $G(K,H)\le A_K(H)F$, with $A_0=1$ and the same recurrence with $F$ replaced by one. The [finite bound](../../../lean/lean-4.34.1/Response/Regular/RepairTape.lean) keeps at least $1/(2A_K(H))$ of every tape. Absence of cyclic sockets implies absence of exposure by [strict branch decrease](RESIDUAL-CYCLES.md). Summing over the incoming tapes proves the result.
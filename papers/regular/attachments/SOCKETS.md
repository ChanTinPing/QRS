# Fixed socket constraints and cycle scales

Let $I$ be a finite set of $N$ sockets and $\tau$ any fixed-point-free involution on $I$. For a uniform permutation $\sigma$, match socket $i$ with $\sigma\tau\sigma^{-1}(i)$. For any list of $e$ disjoint prescribed pairs the probability all of them are matched is
$$
 \prod_{i=0}^{e-1} \frac{1}{N-2i-1}.
$$
The statement includes the empty product. To add a new pair $(a,b)$ to the list, consider all possible as-yet unused partners of $a$. Transposing two of these partners leaves the old prescriptions fixed and gives a bijection between the two events. No used socket can be a new partner, since the matching is an involution. Summing these equally numerous events proves the product formula inductively. [Sockets.lean](../../../lean/lean-4.34.1/Response/Regular/Sockets.lean) proves this by counting permutations.

With $N=dn$ for fixed $d>0$ write the product as $P_e(n)$. Then $n^eP_e(n)\to d^{-e}$ and, whenever $v<e$, $n^v P_e(n)\to0$. In particular the $O(n^v)$ placements of a fixed overlapping prescription with $e>v$ contribute $o(1)$ to an unweighted moment. A cycle of length $j$ on distinct vertices has $(n)_j[d(d-1)]^j/(2j)$ placements: order the vertices, choose the two ordered sockets at each and quotient by starting point and direction. This convention counts the two orders of a loop's sockets and the four directed starts of a double edge. For $j\ge1$ the resulting expression tends to
$$
 \frac{(n)_j[d(d-1)]^j}{2j}P_j(n)\longrightarrow\frac{(d-1)^j}{2j}.
$$
[CycleScale.lean](../../../lean/lean-4.34.1/Response/Regular/CycleScale.lean) proves these limits including the scale for fewer vertices than edges. The enumeration of placements, classification of overlapping patterns and the extra tilted factor for a cycle require the combinatorial and local-limit arguments in [Marked Pairings, §5](MARKED-PAIRINGS.md).
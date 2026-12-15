# From a random socket order to the labelled graph law

This appendix supplies the model comparison used when conditioning the warning count on simplicity.

Take any fixed-point-free involution $\tau$ on the $dn$ named sockets and a uniform permutation $\sigma$. The matching is $f=\sigma\tau\sigma^{-1}$. Its law assigns to each fixed-point-free involution the mass
$$
 c_{n,d}=\prod_{i=0}^{dn/2-1}(dn-2i-1)^{-1}.
$$
Indeed partition the domain of the prescribed involution into pairs, removing both endpoints at every step. Agreement with one orientation of each pair is agreement on the whole domain. Apply the [prescribed socket formula](SOCKETS.md).

For a fixed labelled simple graph $G$, call $f$ a realization if it is involutive, its sockets at any vertex have distinct partner vertices and its projected neighbours are exactly those of $G$. Such a realization forces degree $d$ at every vertex. A realization is equivalent to a collection of bijections from each vertex's sockets to its neighbours: to match socket $i$ at $v$, read its neighbour $w$ and take the unique socket of $w$ labelled by $v$. The two choices are mutual inverses, since applying the operation twice returns the original socket. This gives $(d!)^n$ realizations of every regular $G$.

Consequently the unconditioned probability $p_G$ of realizing $G$ is $c_{n,d}(d!)^n$ for regular $G$ and zero otherwise. For any real statistic $g$ on labelled simple graphs,
$$
 \frac{\sum_G p_G g(G)}{\sum_G p_G}
 =\frac{1}{|\mathcal R_{n,d}|}\sum_{G\in\mathcal R_{n,d}}g(G)
$$
when the sample space is nonempty. Here $\mathcal R_{n,d}$ is the set of labelled simple regular graphs. The identity in Lean uses the convention $0/0=0$ when there is no such graph. The existence of $\tau$ is an explicit hypothesis.

[ProjectionLaw](../../../lean/lean-4.34.1/Response/Regular/ProjectionLaw.lean) proves the bijection and fibre count, and [Uniform](../../../lean/lean-4.34.1/Response/Regular/Uniform.lean) proves the matching law and the conditioned equality for every statistic. These statements do not estimate the asymptotic probability that the matching is simple.
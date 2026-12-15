# Isolated soft vertices on paired tapes

The [checked statement](../../../lean/lean-4.34.1/Response/Regular/IsolationLoss.lean) is uniform for all sufficiently large $k$ at fixed window constant $C$. Write $d=n+1$, assume $|n-2k\log k|\le C\log k$ and use a [fixed input](../../../lean/lean-4.34.1/Response/Regular/StarProfile.lean) $p$ in the endpoint interval. Fix $\eta$ with $e^\eta-1\le\delta/2$, where $0<\delta\le 0.001$. Then for all sufficiently large $N$ and every exact profile of this precision, discarding messages with fewer than
$$
 b=\lfloor 0.488N/k\rfloor
$$
isolated soft vertices costs at most $4000k/N$ times the unrestricted first moment at that profile. This leaves room for the bit cost of short cycles in [the paired second moment](TWIN-SECOND.md). No forest condition has been used here.

## A variance bound on one class

Let $U$ be a set of $M>1$ sockets paired among themselves by a fixed-point-free involution $r$, on any finite uniform outcome space invariant under switching two names inside $U$. For $0\le f(i,j)\le 1$ set
$$
 X=\sum_{i\in U}f(i,r(i)),\qquad
 \mu=\frac1{M-1}\sum_{i\in U}\sum_{j\ne i} f(i,j).
$$
If a switch increases a test $F$ by at most $c$, then
$$
 \mathbb E[XF]\le\mu\mathbb E[F+c].
$$
Indeed, the switch of $a,b\ne i$ bijects outcomes pairing $i$ to $a$ with those pairing $i$ to $b$. Average the resulting inequality over $a$, multiply by $f(i,b)$ and sum over $i,b$. Apply the result with $F=\pm1$ to get $\mathbb E X=\mu$. A switch touches at most the two sockets and their two mates. Taking $F=X$ and $c=4$ proves [the variance bound](../../../lean/lean-4.34.1/Response/Regular/SelfVariance.lean)
$$
 \operatorname{Var}X\le 4\mu.
$$
The implementation uses unnormalized sums, so even an empty set of consistent pairings is harmless.

## The residual score

Fix an incoming tape of the prescribed type. Choose $U$ to consist of the double-wild ports and take $f$ to indicate intersecting lists at the two vertices. Every residual edge has two soft endpoints, so its two outgoing messages are wild. Thus $X$ counts all directed residual edges, including both orientations of loops. Write $H_c$ for the number of sockets in $U$ whose vertex list contains $c$. The numerator of $\mu$ is at most $\sum_c H_c^2$.

Put $\alpha=1-kp$. The empirical comparison gives
$$
 H_c\le N A,\quad M\ge NB,\qquad
 A=d e^\eta k\alpha(1-2p)^n/Z_d,\qquad
 B=d e^{-\eta}\alpha^2/q.
$$
For the first inequality, at any selected position there must be a wildcard and the word must miss $c$ and at least one other colour. For a fixed second colour the independent weight is exactly $\alpha(1-2p)^n$ by the product formula. Summing over the other colours and all positions gives the claim. The second inequality follows from the port law. Since $B>0$, eventually $M>1$. Both wildcard factors cancel in
$$
 \frac{k\mu}N\le \frac{2k^2 A^2}{B}
 \le 2e^3\frac d{k^2} q
    \left(\frac{k^4(1-2p)^n}{kZ_d}\right)^2.
$$
The [window limits](../../../lean/lean-4.34.1/Response/Regular/ResidualScale.lean) bound this by $0.001$ uniformly at large $k$.

There are at least $0.49N/k$ soft vertices by [the centre estimate](../../../lean/lean-4.34.1/Response/Regular/TwinLimits.lean). Each nonisolated soft vertex contributes at least one directed residual edge. Failure of the bound on $b$ therefore forces $X\ge\mu+s$ for $s=0.001N/k$. Applying the variance bound gives $4\mu/s^2\le4000k/N$. The proof [first bounds the fraction of pairings for each tape](../../../lean/lean-4.34.1/Response/Regular/ResidualIsolated.lean) and [then sums over tapes](../../../lean/lean-4.34.1/Response/Regular/ResidualTransfer.lean) using the bijection between paired tapes and valid messages.

Residual component sizes, residual cycles and the short-cycle budget for all edges still need separate estimates.
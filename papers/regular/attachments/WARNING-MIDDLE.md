# Intermediate warning pairs on the socket network

[warning_middle](../../../lean/lean-4.34.1/Response/Regular/WarningMiddle.lean) specializes the [common multiplicity and balance proofs](../../er/attachments/BITS.md) to regular pairings and applies the [all-types estimate](ALL-TYPES.md). It does not require an extension-count hypothesis.

The full degree is $d$. Fix $0<\delta\le0.001$ with $100e^2\delta\le0.05$. Eventually for all $k$ and all $d$ in the band $|(2k-1)\log k-d-1|\le1/500$, there is an integer $n$ such that the following holds for all sufficiently large vertex counts $N$. The balance tolerance is $\lambda=\min(\delta,1/(n+1))$.

Use any socket tape $v:I\times\{0,1\}\to V$ containing each vertex exactly $d$ times. Under a uniform permutation, pair the entries at each index of $I$. On each realization take a family of pairs of warnings. It may depend on the entire permutation. Its expected cardinality is at most
$$
 \exp[-0.02N/k]
$$
provided it is empty or satisfies the following restrictions on that realization.

## Deterministic restrictions

* The assignments belong to a common family of valid warnings. No residual supported set occurs, as required by **Eligible** with zero exceptional vertices. At least $b>0$ soft vertices are isolated in the residual graph. For suitable blocks, residual edges stay in a block and twice $k$ times the sum of the squared block sizes is at most $t^2$, with $t>0$.
* For each assignment and colour, let $Y$ be its expected count in a uniformly random admissible extension. Require $|kY/N-1|+kt/N\le\lambda$. Each hard colour has frequency at least $(1-\delta)/k$.
* Some hard overlap cell, measured in units of $N/k$, is at least $5\delta$, and some row has all hard entries at most $1-5\delta$.
* A set of sockets $B$ meets every nonempty supported set of size less than $r$, for some positive integer $r$. Require
$$
  |B|+\lfloor Nd/r\rfloor+0.475N/k\le b-1 .
$$

## Proof

The tested extensions have rescaled marginal counts within $\lambda$ of one. Passing from a pair of hard centre assignments to any pair of such extensions increases each rescaled overlap entry by a nonnegative amount bounded by the sum of the corresponding increases in the two rescaled marginal counts. These increases total at most $4\delta$. Thus each extension pair is in the ordinary middle family at tolerance $1/(n+1)$ with threshold $\delta$.

For a given matching, each eligible assignment yields at least $2^{b-1}$ tested extensions by the block variance estimate. With no exceptional vertices they are proper, including the constraints at repeated edges. By the fixed-extension theorem with empty exceptional set each full colouring has at most $2^{|B|+\lfloor Nd/r\rfloor}$ preimages. Double counting pairs and using the last restriction gives a ratio at most $\exp(-0.64N/k)$, since $0.95\log 2>0.64$. The ordinary estimate supplies the factor $\exp(0.62N/k)$.

This proves the transfer for any family cut out by those restrictions. The probabilities of the restrictions under the planted law, including control of the conditional means, and the contributions outside this middle range are separate issues.
# Two choices on the paired regular model

The result [Twin.second](../../../lean/lean-4.34.1/Response/Regular/TwinSecond.lean) works in the same model of named sockets and randomly permuted pairs as [type conditioning](TYPE-EXPANSION.md). It discharges the balance conditions from the earlier [restricted second moment](PRUNED.md). In particular one no longer needs a limit theorem for conditional extension means.

## Quantifiers and estimate

Fix $\delta>0$ with $\delta\le 0.001$ and $100e^2\delta\le 0.05$. For every sufficiently large $k$ and every $d=n+1$ in the middle band $|(2k-1)\log k-d-1|\le 1/500$, choose any $\epsilon>0$. There are a margin precision $j$ and a tolerance $\rho>0$. For every sufficiently large $N$ the bound below is uniform in the following choices.

* Use $N$ vertices $V$ and a bijection $\varphi:E\times\{0,1\}\simeq V\times[d]$. A uniform permutation $\sigma$ of the domain gives the pairing by transporting the pairs via $\varphi\sigma$.
* Take a [fixed input and profile](../../../lean/lean-4.34.1/Response/Regular/StarProfile.lean) in the endpoint interval with $e^\eta-1\le\delta/2$. The profile fixes the histogram of the incoming words.
* Keep any family $U_\sigma$ of messages at each pairing obeying [Cut](../../../lean/lean-4.34.1/Response/Regular/TwinCut.lean). Write $Z_\sigma=|U_\sigma|$ and $L_\sigma$ for the number of ordered pairs in the family whose entire hard overlap matrix, measured in units of $N/k$, is at most $5\delta$ entrywise.

Then
$$
 \mathbb E Z_\sigma^2 \le \mathbb E L_\sigma+
 e^{\epsilon N}\mathbb E Z_\sigma+e^{-0.02N/k}.
$$

An empty family is allowed. At each nonempty family the cut uses a set of bad sockets with the local sparsity condition at length $\ell>0$. Put $B=|\mathrm{bad}|+\lfloor Nd/\ell\rfloor$. Require $B\le\rho N$ and a positive integer $b$ with $b-1\ge B+0.475N/k$. Each message must have the prescribed type, satisfy the existing eligibility conditions with zero exposed vertices and at least $b$ isolated soft vertices, and satisfy the expansion test with radius $r$ such that $2r\le\rho N$. The block sizes in eligibility use tolerance $t>0$ with
$$
 e^\eta-1+2kt/N\le \min(\delta,1/(j+1)).
$$
The choices of blocks may depend on the message. The tests are the $k$ colour indicators.

## Derivation

For a single incoming word let $s_i$ equal the reciprocal of the number of absent colours when $i$ is absent, and zero otherwise. The star weight vanishes on words with no absent colours. Renaming the colours preserves this weight and permutes the $s_i$, giving $k\mathbb E s_i=1$ by summation. The actual individual list means are these same functions of the incoming words. [Empirical comparison](../../../lean/lean-4.34.1/Response/Regular/TwinCompare.lean) gives rescaled means in $[e^{-\eta},e^\eta]$. Hence all extensions from [two choices](TWIN.md) satisfy the required marginal tolerances.

For hard centres the star expectation of the rescaled indicator of any one colour is $1-Y_d/Z_d$. For soft centres it is $kY_d/Z_d\to 1/2$. The same comparison gives hard margins in $[1-\delta,1+\delta]$ and at least $0.49N/k$ soft vertices. This last estimate counts all soft vertices, before imposing isolation. Equality of the incoming histograms also gives exact equality of the total hard counts.

The [middle cover](../../../lean/lean-4.34.1/Response/Regular/TwinCover.lean) now pays for each pair by at least $2^{2(b-1)}$ ordinary pairs, with reverse multiplicity at most $2^{2B}$. Every ordinary pair in the image is proper on the named pairing and lies in the enlarged ordinary middle range. Averaging the cover uses the ordinary estimate $e^{0.62N/k}$ and the bit saving $e^{-0.64N/k}$. The [near bound](../../../lean/lean-4.34.1/Response/Regular/TwinNear.lean) uses the hard upper margins with zero hard-count error. Summing the three ranges proves the estimate.

The proof does not estimate the number of warnings meeting all these restrictions. In particular it does not supply a survival probability for the forest cut. A sharp bound on the low range and the cycle limits remain necessary for the conditioning argument.
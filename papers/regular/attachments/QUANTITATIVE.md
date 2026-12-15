# Explicit error in the warning rate

Write $c=(2k-1)\log k-d$ as in (6). For any $C\ge0$, for all sufficiently large $k$, every integer $d$ with $|d-2k\log k|\le C\log k$, and **every** $p$ in the fixed-point bracket,
$$
 \left| k\Sigma-\frac{c-1}{2}\right|
 \le (49C+507)\frac{\log k}{k}.
$$
Here $\Sigma=\log Z_d-(d/2)\log(1-kp^2)$. This supplies the error scale in (6) even before solving the fixed-point equation. In fact the following explicit stronger hypotheses suffice in place of the asymptotic cutoff and bracket:
$$
 k\ge\max(6,C),\quad p\ge0,\quad 0\le k(1-kp)\le2,\qquad
 e=(12C+120)(\log k)/k\le1/20 .
$$
These constants are chosen for a short proof and do not yield a practical cutoff.

For $1\le n\le3$ the [power estimate](../../../lean/lean-4.34.1/Response/Regular/PowerError.lean) gives
$$
 \left|k^{2n}(1-np)^d-1\right|\le e.
$$
Use $np\le3/k$, $n(1-kp)\le6/k$ and $1-np\ge 1/2$ in the logarithmic bounds of [the window theorem](WINDOW.md). The logarithm has absolute value at most $e/2$. For $| \log y |\le u\le1/2$ we have $-u\le y-1\le uy$, hence $y\le2$ and $|y-1|\le2u$.

Now $1/k\le e$, $|kT_1-1|\le e$, $|k^2T_2-1/2|\le e$ and $k^2T_3\le e$. Therefore $|k^2(T_1-Z_d)-1/2|\le2e$ by the three-term bounds, and $kZ_d\ge1-2e$. Applying the two-sided log inequality gives
$$
 |k\log(T_1/Z_d)-1/2|\le4e.
$$
See [LossError](../../../lean/lean-4.34.1/Response/Regular/LossError.lean). The [exact rate decomposition](RATE.md) and the annealed estimate show that the total error is at most
$$
 4e+9d/k^2+C(\log k)/(4k).
$$
Since $d\le3k\log k$, this implies the stated result. [Quantitative](../../../lean/lean-4.34.1/Response/Regular/Quantitative.lean) contains the finite and eventually uniform theorems and a recurrence proof that $Z_d>0$.
# One restricted family for both estimates

Take $0<\delta\le10^{-6}$ with $100e^2\delta\le .05$. For every sufficiently large $k$, take $d=n+1$ in the middle band and a fixed input $p$ in the specified endpoint interval. Write $M=Nd/2$ and $Z_d=Z(p,k,d)$. The sample is a uniform permutation of the $2M$ sockets, grouped into $M$ ordered pairs with any fixed identification of sockets with vertex positions.

For every $\epsilon>0$ there is a width $0<\eta\le\epsilon$ and a constant $c>0$ such that, for every sufficiently large admissible size, a compatible exact star profile of this width exists. Choose **any** such profile. Let $X$ count its valid messages satisfying the restrictions below and let $Y$ count the ordered low pairs from these same messages. Then

$$
q^M\mathbb EX\ \ge\ c Z_d^N e^{-\epsilon N},
\qquad
\mathbb EX^2\ \le\ \mathbb EY+e^{\epsilon N}\mathbb EX+e^{-.02N/k}.
$$

Every sample with $X>0$ admits a proper $k$-colouring of all its pairs. These conclusions hold simultaneously by [Twin.moments](../../../lean/lean-4.34.1/Response/Regular/TwinMoments.lean).

## Order of the choices

[Paired second moment](TWIN-SECOND.md) gives an accuracy index $j$ and change budget $\rho>0$. Choose $0<\alpha\le\min(\rho/4,.001/k)$, a positive integer $L\ge d/\alpha$ and $\tau>0$ with $2k\tau\le\min(\delta,1/(j+1))/2$. Narrow the width by [type conditioning](TYPE-EXPANSION.md), with expansion radius $\lceil\alpha N\rceil$ and slack small enough that $e^\eta-1\le\min(\delta,1/(j+1))/2$.

[The family](../../../lean/lean-4.34.1/Response/Regular/TwinErrors.lean) requires no exposure, the [isolated vertex floor](ISOLATION.md), a [sum of squared block sizes](BLOCK-SIZES.md) at most $(\tau N)^2/(2k)$, the [sparsity test](SPARSITY.md) at $L$ with budget $\alpha N$, and the planted expansion test at this radius. The sparsity cost including long components is at most $\alpha N+\lfloor Nd/L\rfloor\le2\alpha N$. Thus the isolated floor retains the margin $.475 N/k$ after this cost and integer rounding. Twice the rounded change radius fits into $\rho N$ for large $N$. The [cut verification](../../../lean/lean-4.34.1/Response/Regular/TwinKeep.lean) then supplies the hypotheses of the paired second moment estimate, and [colour extraction](../../../lean/lean-4.34.1/Response/Regular/TwinColouring.lean) uses the same eligibility witness.

For the first moment start with all valid messages of that type. [Forest switches](FOREST-LOWER.md) retain a fixed positive fraction. Charge failures of the other four tests against the **full** typed mean. The relative costs for isolation, block size and sparsity are $O(1/N)$ at fixed parameters. The expansion cost is at most $e^{-\alpha N/16}$. Their sum eventually falls below half the forest fraction, proving [the retained fraction bound](../../../lean/lean-4.34.1/Response/Regular/TwinFraction.lean). No independence among tests is used.

The estimate leaves $\mathbb EY$ explicit. Sharp asymptotics even for the first moment require additional work before applying small subgraph conditioning.
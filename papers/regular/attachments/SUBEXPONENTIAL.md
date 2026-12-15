# Positive sign and a subexponential pairing bound

[The checked theorem](../../../lean/lean-4.34.1/Response/Regular/Subexponential.lean) is named `Response.Regular.subexponential_colourability`. Suppose
$$
|(2k-1)\log k-d-1|\le 1/500,
\qquad q(p,k)^d < Z(p,k,d)^2
$$
at a bracketed warning root. For every sufficiently large $k$, every such integer $d\ge3$ and every $\varepsilon>0$, all sufficiently large $N$ with $Nd$ even satisfy
$$
\Pr[\text{the uniform pairing admits a proper }k\text{-colouring}]\ge e^{-\varepsilon N}.
$$
The identification of the $Nd$ labelled slots with the two ends of $Nd/2$ labelled pairs is arbitrary. A uniform permutation is applied before pairing. The event tests both endpoints of every pair, including loops.

Write $R=\log Z_d-\frac d2\log q$. By [the sign test](../../../lean/lean-4.34.1/Response/Regular/Boundary.lean), $R>0$. [The fixed-input check](../../../lean/lean-4.34.1/Response/Regular/LowRoot.lean) uses positivity and the defining scalar equation. Choose a constant $\delta>0$ with $5\delta\le10^{-22}$ and $100e^2\delta\le .05$. Then the hypotheses of both [typed moments](TYPED-MOMENTS.md) and [finite low-pair counting](LOW-COUNT.md) hold. Take $s=\varepsilon/6$, and first obtain the width upper bound from low-pair counting with slack $s$. Apply typed moments with slack at most this width bound and at most $s$. It returns a width and a type for every large admissible size, as well as a positive constant $c$ independent of that size.

For the resulting count $X$ and its mean $x$ we have

$$
x\ge c e^{N(R-s)},\qquad
\mathbb EX^2\le e^{N(2R+s)}+xe^{Ns}+1.
$$

Eventually $x\ge e^{N(R-2s)}$, so each term of the upper bound is at most $e^{5Ns}x^2$. Absorb $3$ in $e^{Ns}$ and apply Cauchy with the indicator of colourability. A positive count certifies a colouring. [Low.colourable_of](../../../lean/lean-4.34.1/Response/Regular/LowColourable.lean) carries out this argument, which only needs $R\ge0$.

This lower bound permits probabilities tending to zero. The passage to high probability conditional on simplicity still requires the sharp estimates in [Warning I](WARNING-REDUCTION.md), §§3 and 7.
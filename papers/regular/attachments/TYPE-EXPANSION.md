# A first moment lower bound and expansion under type conditioning

Theorem [profile_expansion](../../../lean/lean-4.34.1/Response/Regular/ProfileExpansion.lean) gives a normalized planted statement for a single type, available at every large admissible size. This is a joint application of [integer balance](ROUNDING.md) and [the absolute expansion estimate](EXPANSION-LOSS.md).

Use the notation of [Expansion loss](EXPANSION-LOSS.md) with $d=n+1$, $2M=dN$. Take fixed $0<\delta\le10^{-6}$ and fixed $C$. For all sufficiently large $k$, take any $n,p$ satisfying that degree window and interval, and [FixedInput](../../../lean/lean-4.34.1/Response/Regular/StarProfile.lean). This last condition records $k\ge2$, positive letter weights, $q,Z_n>0$ and the scalar equation $(1-kp)Z_n=Y_n$. It implies $Z_d=qZ_n>0$.

For any $\rho,\varepsilon>0$ there is an $0<\eta\le\varepsilon$ such that at every sufficiently large admissible $N$ there exists an exact star type with the following properties.

* Its law is between $e^{-\eta}$ and $e^\eta$ times the independent star law at every word, including words of zero weight.
* Its port histogram is symmetric with every entry even.

Write $X$ for the number of valid warnings of such a type on the random pairing, and $X_{\rm bad}$ for the number among them violating the internal support restriction at any cutoff $r\ge\rho N$. For **every** type satisfying the two properties,
$$
  q^M\mathbb E X\ \ge\ Z_d^N e^{-\varepsilon N},\qquad
  \mathbb E X_{\rm bad}\ \le\ e^{-\rho N/16}\mathbb E X.
$$
Thus the second inequality is a failure probability bound when the planted law weights all pairs of permutation and valid warning of that type equally. It does not assert a lower bound for the probability of colourability under the uniform graph law.

## Proof

Let $\pi$ denote the independent star law and $\widehat\pi$ the selected law. [The induced port formula](../../../lean/lean-4.34.1/Response/Regular/StarDist.lean) gives the ordered label law $\mu_{ab}=\theta_a\theta_b/q$ on allowed pairs, zero elsewhere. It is symmetric. The all-wildcard input word has positive weight and only wildcard-wildcard labels since $k\ge2$. The [rounding argument](ROUNDING.md) now constructs the stated type at every admissible size.

Let $\ell$ be the port distribution induced by $\widehat\pi$. The same pointwise multiplicative bounds hold between $\ell$ and $\mu$ by summing nonnegative counts. In particular every occurring pair is allowed. For $\eta\le1$ and large $k$ each occurring label has mass at least $e/(100k^2)$ since $\theta_a\ge2/(5k)$ and $q\le1$. This verifies both frequency restrictions in the absolute expansion estimate.

The probability of the selected type under independent stars is at least $(N+1)^{-a}e^{-\eta N}$, where $a=(k+1)^d$. For every tape of that type the compatibility lower estimate from [Rounding](ROUNDING.md) applies using $\mu$ and $\ell$. Thus with $b=(k+1)^2$,
$$
 \frac{q^M}{Z_d^N}\,\mathbb E X
 \ge (N+1)^{-a}(M+1)^{-b}e^{-\eta N}.
$$
[The count identity](../../../lean/lean-4.34.1/Response/Regular/ProfileMean.lean) sums over this type with the correct normalization. Choose $\eta$ below $\min(\varepsilon,\rho/16)$ and at most both $1$ and the tolerance of the absolute expansion estimate. Absorb the polynomials at fixed $k,d$ and apply the lower estimate with exponent $\min(\varepsilon,\rho/16)$. Dividing the absolute loss by this lower bound gives the claimed relative estimate.

## Scope

This proves the expansion assertion with a fixed positive support threshold on a sufficiently narrow type. No positive lower bound for the entire forest-restricted count has been used. For the full moment argument one must also handle residual components and the other restrictions, and recover the sharp local constants across the range of contributing types. The exponential lower bound here alone is insufficient for those constants.
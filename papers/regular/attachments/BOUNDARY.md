# Locator, boundary degree and exact remaining inputs

Let $m=k-1$, $L=\log(m^2/(m^2-m+1))$ and $x=2\log m/L+1/2$. The locator of (1) is $a(k)=\lceil x\rceil$. For $m\ge2$ the following bounds hold:
$$
 L\ge\frac1{2m},\qquad
 |L-(m^{-1}-m^{-2}/2)|\le3m^{-3},\qquad
 |2/L-(2m+1)|\le20/m.
$$
Indeed apply the two-term logarithm bound to $z=m^{-1}-m^{-2}$ in $-\log(1-z)$ and use $0\le z\le1/2$. Multiplication by $2m+1$ and division by the lower bound on $L$ give the reciprocal estimate. See [RatioSeries](../../../lean/lean-4.34.1/Response/Regular/RatioSeries.lean).

The elementary logarithm inequalities give
$$
 2-1/m\le (2m+1)\log((m+1)/m)\le2+1/m .
$$
Thus $|(2k-1)\log k-x-3/2|\le(20\log m+1)/m$. Rounding and writing $c(k,d)=(2k-1)\log k-d$, [LocatorBound](../../../lean/lean-4.34.1/Response/Regular/LocatorBound.lean) yields
$$
 1/2-\epsilon\le c(k,a(k))\le3/2+\epsilon
$$
for every fixed $\epsilon>0$ and all sufficiently large $k$.

## Separating the integer cases

Take $\epsilon=1/20$. For $d<a(k)$ one has $c(k,d)\ge29/20$. For $d>a(k)$ one has $c(k,d)\le11/20$. At equality and $d\ge3$, [Boundary](../../../lean/lean-4.34.1/Response/Regular/Boundary.lean) gives a unique root with positive denominator and strict sign. This uses [the uniform window theorem](WINDOW.md) with $C=7$. The comparison of $Z_d^2$ with $q^d$ is exactly the comparison of the warning rate with zero. The [quantitative expansion](QUANTITATIVE.md) gives
$$
 |k\Sigma-(c(k,d)-1)/2|\le850(\log k)/k.
$$
In particular the positive case needs to be treated only for
$1-1700(\log k)/k\le c(k,d)\le31/20$.

## What the conditional theorem needs

[ModelInputs](../../../lean/lean-4.34.1/Response/Regular/ModelInputs.lean) states the remaining inputs separately. Each is required for every sufficiently large fixed $k$.

1. `OuterEstimates` requires the two fixed-slack colourability limits above, and noncolourability at the locator for negative warning rate. The manuscript invokes CEH and ACG. Their probabilistic theorems are not formalized here.
2. `InnerEstimates` requires the existence of `MomentData` at the locator in the indicated positive range. These are an upper triangular representation with spectral bounds, a nonnegative normalized count supported on valid forest witnesses, the ordinary and tilted mixed factorial limits and the corresponding second-moment upper bound. There is no assumed colourability limit in this input. Proving the estimates for the actual restricted count still requires the model analysis in the three companion papers.

The theorem `sides_from_estimates` applies the comparison bounds and the [operator criterion](OPERATOR.md). It resolves the integer split of (4) conditionally. Then [onePoint_of_estimates](../../../lean/lean-4.34.1/Response/Regular.lean) derives (5) with the explicit choice `answer positiveAt d` over all admissible sizes, for every sufficiently large fixed degree. **Both inputs above are open in this formalization.**
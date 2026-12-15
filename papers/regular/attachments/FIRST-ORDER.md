# Uniform proof of (P)

[uniform_derivative](../../../lean/lean-4.34.1/Response/Regular/UniformDerivative.lean) proves inequality (P) of [POINTWISE](POINTWISE.md) for all couplings with a symmetric directed port table. No hard-overlap cutoff or entropy feasibility hypothesis is used for this inequality. For every fixed window constant $C$, $0<t\le1/2$ and $A\ge20\,000\,000$, the theorem holds for all sufficiently large $k$, every tail length $n$ with $|n-2k\log k|\le C\log k$ and every planted fixed point $p$ in the given bracket. The full degree is $d=n+1$.

Let $\ell=\log k$, $z=k^{-1/2}$ and $\varepsilon=128/\ell^5$. At $\ell\ge4$ one has $\log(k-1)\ge\ell/2$ and
$\varepsilon P_{\rm cut}\ge4/k$ by [line_epsilon](../../../lean/lean-4.34.1/Response/Regular/SwitchCoefficients.lean), so [LINES](LINES.md) applies. Write $c=(*,a_2)$, $e=(a_1,*)$, $f=(*,*)$ as in [SWITCH](SWITCH.md). Denote the three signed sums there by $S_1,S_2,S_{12}$.

If $a_1$ is hard, zero row sum writes $S_1$ as minus the two line masses of the shift at $*$ and $a_1$. The bound $0\le e_c\le3$ gives $e_c\le2V_c$, so $|S_1|\le2240V_c$. If $a_1=*$ then $c=a$ and $S_1$ is $k-1$ times the wildcard line mass. The same identities apply to the other coordinate. In all cases, with $R_a=k(1056zV_a+32\varepsilon e_a)$,
$$
 |S_1|\le2240V_c+R_a,\qquad |S_2|\le2240V_e+R_a.
$$
For the double sum the product of the jump weights has absolute value at most $k$ unless $a=f$, where we use $k^2$. Thus
$$
 |S_{12}|\le448k^2zV_f+448k^3zV_a.
$$
See [SingleJump](../../../lean/lean-4.34.1/Response/Regular/SingleJump.lean) and [DoubleJump](../../../lean/lean-4.34.1/Response/Regular/DoubleJump.lean).

The finite estimates $d\le4k\ell$, $\mu_b\le4/k^2$, $\mu^0_a\ge1/(32k^2)$ and $\beta\le2/[k(k-1)]$ give
$$
 \frac{d\beta\mu_b}{\mu^0_a}\le\frac{2048\ell}{k},\qquad
 \frac{d\beta^2\mu_b}{\mu^0_a}\le\frac{8192\ell}{k^3}.
$$
Combining the estimates in [TransferBound](../../../lean/lean-4.34.1/Response/Regular/TransferBound.lean) yields
$$
 |F_a|\le A\ell^6(zV_a+z^2 B_a)+A\ell^{-4}e_a,\qquad
 B_a=V_a+V_c+V_e+zV_f.
$$
[DerivativeEstimate](../../../lean/lean-4.34.1/Response/Regular/DerivativeEstimate.lean) verifies the application to the actual row shifts, including normalization and all support conditions.

## What remains

[uniform_remainder](../../../lean/lean-4.34.1/Response/Regular/RemainderCriterion.lean) now leaves a single local input (Q) for the low-overlap proof. The hypothesis concerns the endpoint logarithm minus its derivative evaluated at zero. Its proof still requires bounds for the conditional product on regular and exceptional rows. The wider random regular graph theorem has other dependencies listed in [VERIFICATION](VERIFICATION.md).
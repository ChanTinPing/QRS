# 3-SAT North XI. Integer replay of the Poisson-arm substitution

Internal arithmetic supplement. This checks the numerical assertions in [South XXVII (5)–(6)](NULL-SURROGATE.md) with no complex ball arithmetic or floating-point calls. The hypotheses, interpolation remainder, transform identity, thinning estimate and contour bounds are exactly those in XXVII. In particular the 72 true moment enclosures, their first-power sum bound and the selected zero bracket are **inputs**, not conclusions of this check.

Use [verify_integer_arm.py](verify_integer_arm.py), the decimal tables of [verify_null_arm.py](verify_null_arm.py) and the rational **moments** routine from [verify_integer_caps.py](verify_integer_caps.py) side by side:

    python3 -B verify_integer_arm.py

Use assertions. The arm file is parsed only for the literals raw, pxraw and armraw. The arithmetic uses Python integers and fractions.

## 1. Direct moment comparison

Denote $B=2^{160}$ throughout. The code uses lower and upper $c_h$ from the six-node remainder extended to $h=1593$ at denominator $10^{19}$. For the 29-point proxy, evaluate the $h$th power of each point by repeated downward fixed-point multiplication at scale $B$. Its absolute error is at most $h/B$. In the proxy mean add one unit for the final division. Bound the difference of the squares at opposite ends of the two enclosing intervals. Use the true and proxy fourth-power tails separately as in XXVII: the proxy geometric tail starting at $h+1$ is the sum over atoms $x$ of their masses times $x^h x/(1-x)$, with the same upward allowance on $x^h$. This gives the first two bounds of XXVII (5).

## 2. Fixed-point exponential and phase samples

The 29-point pair law has at most 435 points after joining symmetric pairs. The other input is the 62-point arm law. All survivals $a$ in these laws lie in $[2^{-36},1]$, checked on integers. Write $A$ for a survival from the pair law, $L^\circ$ for the product of a Poisson number of copies of $A$ with mean $\lambda$, and $L^\sharp$ for the second law. The script first checks
$$
  E A^{-1}<1.41,\quad
  \overline\lambda(E A^{-1}-1)<2.48,\quad
  E(L^\sharp)^{-1}<12.
$$
The odd Taylor polynomial of degree 49 for $e^{-2.48}$ exceeds $1/12$, so $E(L^\circ)^{-1}<12$ throughout the bracket.

The routine **phase** takes a complex $z$ with integer coordinates in units $1/B$ and $|z|\le16$. It evaluates the degree-42 polynomial for $\exp(z/32)$ in divided Horner form, then squares five times. Each complex multiplication with division rounded down componentwise costs less than $2/B$ in modulus. In the Horner stage the propagated error multiplier per step is at most $1/2$; the omitted series is bounded by $2\cdot2^{-43}/43!<1/B$. The error after this stage is below $5/B$. In the five squarings the multiplier at step $j=0,\ldots,4$ is at most $4\exp(2^j/2)$ while the incoming error is below one. Hence every intermediate error is below $15\cdot4^5 e^{15.5}/B<2^{-120}$, justifying the premise as well. No exp implementation is called.

For the primitive phase $\exp(i\log(a)/14)$ first bring $a$ into $[1,2]$ using at most 36 doublings. On that interval set $u=(x-1)/(x+1)$ and sum
$2\sum_{j=0}^{60}u^{2j+1}/(2j+1)$.
Here $u\le1/3$ and the tail is below $1/B$. The downward errors in $u,u^2$ are bounded by $1/B,3/B$; in the $j$th power by $(1+4j)/B$ by induction. Thus the logarithm error on $[1,2]$ is below $2^{15}/B$, including division rounding. Undoing the doublings with the same approximation to $\log 2$ and dividing by 14 yields error below $2^{22}/B$. Since the phase argument is purely imaginary, the resulting primitive phase error is below $2^{-119}$. Its first 350 powers are formed by ordinary complex multiplication at scale $B$; the error is below
$350(1+2^{-119})^{350}(2^{-119}+2/B)<2^{-109}$.

At an atom of mass $p$, the other factor is $p\,a^{(j-1)/2}$, $0\le j\le52$. The downward square root of $a$ exceeds $2^{-19}$. In the initial division by this root the error is bounded by $(2^{37}+1)/B$, using the true root at least $2^{-18}$; subsequent multiplications cost at most $(2^{19}+1)/B$ each. Thus the total error is below $2^{-121}$. Products with the phase powers are accumulated at scale $B^2$ before one final reduction to $B$. Summing at most 435 terms gives a modulus error below $2^{-80}$ for either transform: each weighted term has error below $2^{-89}$, by the preceding bounds and amplitude at most $2^{19}$.

At a mesh pair $(j,m)$ let
$$
 f=E A^{(j-1)/2+i m/14},\qquad
 g=E (L^\sharp)^{(j-1)/2+i m/14}.
$$
The desired difference at the midpoint $\lambda_0$ is $\exp(\lambda_0(f-1))-g$. Forming the first argument with the rounded transform gives error below $2^{-77}$. The modulus of the exact exponential is at most $\sqrt{12}$ by Cauchy–Schwarz applied to $L^\circ$, so this perturbation, the **phase** evaluation error and the error in $g$ together are below $10^{-12}$, the separate outward allowance in each component of the signed difference. The argument size test is done on the actual integers sent to **phase**.

## 3. Weights, tails and the entire bracket

Use the same $D=14$, $0\le j\le52$, $0\le m\le350$ as XXVII, treating both frequency signs by conjugacy. Obtain a rational lower $\pi_0$ for $\pi$ by Machin's identity with the lower (through index 39) and upper (through index 16) alternating arctangent truncations and rounding down. At $t=m/D$ generate an upper $u$ for $\exp(-\pi t)$ by powers of the degree-40 Taylor upper value at $-\pi_0/D$, rounding up at scale $B$. For $m>0$ the two starting doubled gamma densities are
$$
 \frac{1}{\cosh(\pi t)},\qquad \frac{t}{\sinh(\pi t)}.
$$
Upper-bound them by $2u/(1+u^2),2tu/(1-u^2)$ (both functions increasing for $0<u<1$). At zero use $1,1/\pi_0$. For $j\ge2$ apply the positive two-step recurrence with multiplier
$[(j-1)^2/4+t^2]/[j(j-1)]$,
rounding up. Integrate the nonnegative costs with the mesh factor $1/D$ (half for $m=0$). Bound the alias and frequency tails of XXVII using positive Taylor lower bounds of degree 160 for $e^{\pi_0D}$ and $e^{25\pi_0/2}$. The other tail is $48/2^{53}$.

Only now pass from $\lambda_0$ to the entire bracket. In the **continuous** transform, the derivative of $\exp(\lambda(f-1))$ has uniform modulus at most
$\sqrt{12}(1+\sqrt{1.41})<8$, valid for all real frequencies and all nonnegative modes. Its base measure has mass one, since the gamma weights have masses $2^{-j-1}$. Thus the norm grows by at most $8(\overline\lambda-\underline\lambda)/2<4\cdot10^{-10}$, added **after** taking the square root of the midpoint bound including its tails. No cancellation between noisy quantities is used.

## 4. Replay

The upper numerators for the midpoint grid, alias, omitted modes and omitted frequencies at scale $10^{20}$ are respectively 2185, 761, 532908, 138521. The resulting upper bounds are

| Quantity | Upper bound |
|---|---:|
| Primitive squared-moment difference in $\ell^2$ | $9.80014948\cdot10^{-7}$ |
| Compound-arm hit-moment difference in $\ell^2$, full bracket | $8.2520213\cdot10^{-8}$ |
| Combined thinning error in XXVII (6) | $1.5091795492\cdot10^{-5}$ |

These imply the original $9.9\cdot10^{-7}$, $8.3\cdot10^{-8}$ and $1.52\cdot10^{-5}$ allowances used by IX and X. The last inequality uses the measured upper bounds rather than rounding each one to its display target first.
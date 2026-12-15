# 3-SAT North X. Two exact residual columns replace a dense positive-definiteness check

Internal second arithmetic route. Continue [VIII](../estimates/HIGH-POSTERIOR.md) and [IX](INTEGER-MATRIX.md), with the same true stationary channel, selected scalar zero and cap sources. **No proposed decimal optimizer output is trusted.** The check here proves
$$
 \kappa+\frac{\Phi}{2\lambda\beta}<.734,\qquad
  .393\le M\le.411,\quad\kappa\ge.74 .                            \tag{1}
$$
Here $\beta$ is chosen per closed interval as in VIII. This contradicts $\Phi\ge0$ under those hypotheses. Together with IX and the bound $M<.411$ from South XXIX it gives an integer replay of all the matrix ranges. IX already goes through .393, so no extra overlap bins are needed. This does not itself certify the prior or the arm surrogate, nor any of the non-matrix ranges.

**Files.** Run with assertions enabled (tested on Python 3.12 and NumPy):

    SAT3_FAST=0 python3 -B verify_integer_high.py --all

Use [verify_integer_high.py](verify_integer_high.py), [high_witnesses.txt](high_witnesses.txt), [verify_integer_matrix.py](verify_integer_matrix.py) and the same two South inputs as in IX in one directory. Without the flag it runs just the 18 high boxes. No SciPy, FLINT, floating-point proposal generation, matrix factorization library, or real-arithmetic rounding convention is required for this replay. As in IX the prior table is obtained by reading literals, not by executing the old checker.

## 1. The independent scalar majorants

Use the notation of VIII §§1–3 except that we work in **raw** $y$ coordinates as in IX. Thus $W_i=s(s-1)$, $E=2^{40}$, $Z=2^{41}$, and the matrix in the quadratic score is $J/Z$, **including both coordinate weights**. Take the high-$s$ cap .270 in IX and use VIII's piecewise linear upper moment bounds (improved row only for bins starting at .403 or higher). The integers $h=393,\ldots,410$ denote $[h/1000,(h+1)/1000]$; the endpoint constants are exact. All dyadic scalars except where otherwise specified have denominator $E$.

Form VIII (2) as a rational polynomial, using the lower $k_t$ given by IX's **tail**: average $C V^t$ over the surrogate arms by multiplication down at scale $2^{64}$, then round down and subtract .000028 rounded up. The lower prices $w_{jt}$ are exactly the floors after evaluating the alternating polynomials of VIII through degree five at the rational upper $u_j$. Take $p^-$ directly from the rational degree-four formula. Keep the full rational weighted shift with lower left boxes and upper right boxes, so that only the sum of both weighted squared-box widths enters $\epsilon_j$. Use $H^+=1-2\underline\mu$. The functions $\Pi$ and $\nabla\Pi$ at the proposed vector $Y$ are now evaluated exactly.

Let $n_i=\overline c_{s+t}$, $L_i(y)=L(y;n_i)$ as in IX. Put
$$
 f(y)=\eta y^\top(J/Z)y-\sum_i L_i(y_i)/W_i-\beta\gamma\Pi(y).
$$
At $Y$, lower-bound $L_i$ by using the floor of $\sqrt{n_i^2+Y_i}$; enclose $L_i'$ by evaluating the formula from VIII with that floor and the next grid point. For the curvature price $d_i$ of VIII §3 use both endpoint tests, with $m_0$ and $u$ rounded down in the numerator
$A(u+m_0/2)-bn_i^2/(2m_0)$
and up in the positive denominator $\eta(u+m_0)^2$. These choices lower-bound the exact price because the numerator is increasing in each variable and positive. Take the floor of the smaller price.

For any proposed scalar $\rho$ write
$$
 g^*=\nabla f(Y)/\beta-\rho e_{2,0}.
$$
The code uses $g_i$ equal to the ceiling of the upper derivative bound for $g_i^*$. Let $e_i$ be the difference between this ceiling and the *lower* derivative bound. Increase the upper bound on $f(Y)$ by $\beta\sum_i e_i Y_i$. This is sufficient because for all $y\ge0$
$$
    (g^*)^\top(y-Y)\le g^\top(y-Y)+\sum_i e_iY_i .                  \tag{2}
$$
No coordinatewise feasibility is required of the nonnegative proposal $Y$.

## 2. A coercive minor plus two columns

Let $H_0$ be the plain coefficient matrix of $(B_j)_{2\le j\le90}$, without the column and row scalings in VIII. The quadratic remainder above the tangent to $f$ is at most $-\eta (y-Y)^\top A_0(y-Y)$, where
$$
 A_0=\operatorname{diag}(d_i/W_i)-J/Z+\tau H_0^\top H_0,\qquad
 \tau=\frac{\beta\gamma}{\eta H^+}.
$$
Let $I$ be just the two coordinates $(2,0),(3,0)$ and $C$ their complement in the rectangle. With $\delta=1/1000$, the code exhibits positive integers $z_i$ on $C$ such that
$$
 \left(\frac{d_i-\delta}{W_i}-\frac{J_{ii}}Z\right)z_i
   \ \ge\sum_{j\in C,\ j\ne i}\frac{|J_{ij}|}Z z_j .                \tag{3}
$$
It even rounds $\delta$ up. By weighted diagonal dominance (apply $2|ab|\le a^2 z_j/z_i+b^2 z_i/z_j$ pairwise), and dropping the row Gram only in this minor,
$$
            (A_0)_{CC}\succeq\delta\operatorname{diag}(1/W_i)_{i\in C}.
$$
For **any** rational two-column matrix $V$ with $V_I=I_2$, define the exact two-by-two matrix
$$
 R=V^\top A_0 V-\frac1\delta\sum_{i\in C}W_i
            [(A_0V)_i]^\top[(A_0V)_i] .                            \tag{4}
$$
Then $x^\top A_0 x\ge x_I^\top R x_I$ for every real $x$: write $x=Vx_I+r$, so $r_I=0$, and complete the squares in $r_C$. This is an a posteriori certificate. It needs neither a small Schur error assumption nor a positive-definiteness test on a rounded full Gram matrix. The $H_0^\top H_0$ term is kept in both terms of (4).

Use (4) in VIII (5) with $R$ in place of its Schur matrix and $a_0,a_1$ computed **without** $r_i=1/\sqrt{W_i}$, because the raw coordinates are used. The loss is exact rational. For finding $V$ only, the code uses up to 24 rounds of a fixed-point conjugate gradient proposal with a diagonal plus row-Gram preconditioner. The corresponding 89-row solve is tridiagonal because each row of $H_0$ uses only two adjacent $s$ levels. Only the identity on $I$ and the exact expression (4) matter. All matrix-vector products split signed input magnitudes into 21-bit limbs. Since each absolute row sum of $J$ is below $2^{41}$, every signed int64 dot has absolute product sum below $2^{62}$; limb recombination and the final products in (4) use arbitrary integers and rational arithmetic.

## 3. A rational grid price

Use the exact conditional argument of VIII (6)–(9), with correction (2). The polynomial coefficients and a single extra node are free inputs. The mesh uses the cubic grid $1-(1-i/1440)^3$ rounded up on a $2^{-26}$ grid, with duplicates removed and the extra node inserted. Both endpoints are checked. For powers $x^j$ of each node, use repeated downward products at scale $2^{36}$; adding $j$ units gives an upper bound, by induction. For each $g_i^+$ round up on the $2^{-27}$ grid, and evaluate $U_s$ and the two upper prices with upward products. Use the floor at scale $E$ of $\sqrt{1-x}$ in the denominators. If the first price's coefficient $a$ is undefined or its upper bound exceeds 256, **do not use that price on either incident interval**.

For the first price use $v=i/320$ and the interpolation payment of VIII (7) with 320 replacing 800, using upward bounds for $(1-v^2)^{s-1}$ and $v/(1+v)$. In VIII (8) take the lower power for a positive monomial of $D_0$ and the upper for a negative one to lower-bound $D_0$. Bound its second derivative from above at the right endpoint, discarding negative coefficients. Use each available price at both ends before taking the minimum. Then evaluate VIII (9) by rational arithmetic including the correct signed lower endpoint for each subtraction and the $\rho$ term.

All power updates are bounded by $2^{36+26}$ or $2^{27}\cdot320^2$ before division (allow the upward additions in the latter). The sums of the coefficients $g_i^+$ and of the resulting $U_s$ are checked below 101 after rounding. The positive grid product for the first price before rescaling has upper bound $(101+256/2)2^{54}<2^{62}$; the other bounded array sums are smaller. All signed polynomial evaluations and final curvature corrections are done as Python integers.

## 4. Witnesses and outcomes

Each text line is a bin number and a Base85-encoded zlib block. The little-endian record contains 608 unsigned 32-bit integers for $Y$ on the $32\times19$ product stencil, followed by 20 signed 64-bit integers for $\rho$ and the 19 coefficients of $D_0$, then one unsigned 32-bit node. The scales are $2^{32},E,2^{26}$ respectively. The omitted entries of $Y$ use six-point local Lagrange interpolation in $t$ then $s$ with rounding and clipping to zero. These are simply deterministic choices of a tangent; there is **no** assumption on the interpolation error. The data were proposed by the exploratory fit and price LP of VIII on the new signed matrix, recording the stencil of the fit and using the reconstructed tangent for the LP. Neither the LP nor the fitting program is needed to check the proof.

Largest certified upper bounds in (1), rounded upwards at scale $10^{12}$:

| Bin index | Tangent | $\beta,\gamma$ | Maximum numerator |
|---|---:|---:|---:|
| 393–394 | −.70 | .00040, 11 | 729471057148 |
| 395–399 | −.75 | .00050, 10 | 733301632323 |
| 400–402 | −.80 | .00085, 13 | 712979105192 |
| 403–410 | −.80 | .00115, 16 | 683702119672 |

Thus (1) holds with slack. All inputs still refer to the same scalar prior and continuous stationarity inequalities. This is an alternative arithmetic path to the upper-range exclusion, not a stronger claim on the threshold.
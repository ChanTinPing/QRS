# 3-SAT North VIII. High posteriors at large moving price are strictly negative

Internal computer-assisted proof. Use the selected scalar zero, the stationary one-cut channel of [South XXVI](../planting/ONE-CHANNEL.md), and the prior and posterior notation from [North VI](COMMON-WARNING.md). For $P$ with $E[P\mid X]=X$ put $m_{s,t}=EP^s X^t,\ c_j=EX^j,\ M=m_{2,0},\ \mu=c_1$. For two independent copies write $Z=PP',z=XX'$ and
$$
 \kappa=2\lambda E\frac{\sqrt{1-Z}-(1-Z)}{\sqrt{1-z}}.
$$

**Theorem.** Every such stationary channel with $M\ge.390$ and $\kappa\ge.74$ has $\Phi<0$. There is no regularity assumption on the posterior. This is one range of the required sign inequality; no claim here is made about the other ranges or the full reduction to one cut.

**Check.** [verify_high.py](verify_high.py) imports [North VII](FINE-CUT.md)'s [verify_fine.py](verify_fine.py), and South's [verify_middle.py](../planting/verify_middle.py) and [verify_null_arm.py](../planting/verify_null_arm.py). Put these files together and use OPENBLAS_NUM_THREADS=1 python3 verify_high.py with assertions on. My run used NumPy 2.3.5, SciPy 1.17.0, python-flint 0.9.0, ordinary x86-64 binary64 BLAS and extended-precision longdouble. Use the same numerical requirements as [XXVIII](../planting/MIDDLE.md) §4. The earlier proofs and their checks, in particular [XXVII](../planting/NULL-SURROGATE.md) and [XXIX](../planting/KAPPA-CAPS.md), are prerequisites, not replaced by this script.

## 1. Two constraints that cannot be relaxed away together

XXIX gives $M<.411$. Use its caps on $m_{5,0},m_{10,0},m_{20,0},m_{40,0},m_{80,0}$, linearly interpolated in $s$ (convexity), held constant past 80, and combined with $m_{s,t}\le c_{t+1}$. Denote these upper bounds by $\overline m_i$. The row with $M\ge.403$ is only used for original closed intervals having left endpoint at least .403. For $.390\le M<.393$, use the $M\ge.393$ row relaxed to $(.323,.293,.277,.270)$ at indices $10,20,40,80$. This follows directly from XXIX (1), since the coefficients of $M-.393$ are respectively below $.719,1.675,2.185,2.503$ (read the integer numerators in the four records of [the data](../planting/kappa_caps.json)), and the price term has nonnegative sign. In particular $m_{s,0}<.270$ for $s\ge98$ throughout. We use the following pricing bins, subdivided into closed intervals $[l,h]$ of width .001, except width .00025 below .393. The parameters $\beta,\gamma>0$ are free. The tangent at $k$ gives $\eta,b$ as in XXVIII, using upper bounds on $6.40018\,a,b$ certified by rational Taylor brackets for $e^k$.

| $M$ | $\beta$ | $\gamma$ | $k$ |
|---|---:|---:|---:|
| .390 to .395 | .00040 | 11 | −.70 |
| .395 to .400 | .00050 | 10 | −.75 |
| .400 to .403 | .00085 | 13 | −.80 |
| .403 to .411 | .00115 | 16 | −.80 |

Let $i=(s,t)$ index $I=[2,97]\times[0,25]$ in integers, $r_i=1/\sqrt{s(s-1)}$, $y_i=m_{s,t}^2-c_{s+t}^2$, $n_i=\overline c_{s+t}$, the upper moment endpoints of XXVIII, with underbars denoting lower endpoints. The score bound of VII is
$$
 \Phi/(2\lambda)\le E_0+B(y),\quad
 B(y)=\eta (ry)^\top Q(ry)-\sum_i r_i^2 L(y_i;n_i),\quad
 E_0=8.1\cdot10^{-6}\eta,                                           \tag{1}
$$
where $A=2/3-b$, $L(y;n)=(A m+(A-1/3)n)(m-n)^2$, $m=\sqrt{n^2+y}$, and $Q$ is the computed matrix in VII; $ry$ denotes entrywise multiplication. Hereafter the $n_i$ are the **upper** endpoints; in particular $m$ need not be the true moment.

We will bound $\kappa+\Phi/(2\lambda\beta)$, retaining both a convex stationarity condition on $y$ from VI and a two-variable price on $z,Z$. The former supplies missing curvature and the latter controls the actual gradient directions. Optimizing all remaining moments independently at the gradient step would be a substantial loss.

## 2. A convex constraint from a common warning

Use VI (1), with $J=90$, $H=1-2\mu$, $H^+\ge1-2\underline\mu$, and $\psi(x)=(1-e^{-x})/x$. The scalar prior coefficients
$$
 K_{0t}=E\frac{ab}{a+b-ab}\left(\frac{a(1-b)}{a+b-ab}\right)^t,
$$
where $a,b$ here denote independent prior arm survivals, have lower bounds $k_t$ given by substituting the 62-atom surrogate of XXVII and subtracting .000028.

To justify this price, hold one arm fixed and allow the other's hit variable $h=1-a$ or $1-b$ to vary in the unit disk. Each integrand is analytic of modulus at most 2. Indeed the first factor has modulus at most 2 since $|1-xh|\ge1-x$; the powered factor has modulus at most one, using $x|1-h|\le |1-xh|$ for $0\le x\le1$ or $|(1-x)h|\le |1-xh|$. The same holds after replacing $h$ by $1-D+Dh$ for a fixed remaining survival $0<D\le1$. By Parseval, the coefficient sequence has norm at most 2, so changing one primitive pair costs at most twice the first moment-sequence error in XXVII (5) by Cauchy–Schwarz. Telescope over the Poisson list, then change the whole surrogate arm once more by the same argument. Summing both sides costs at most
$$
 4(6.40018\cdot9.9\cdot10^{-7}+8.3\cdot10^{-8})<.000026 .
$$

Take $u_j\ge\min\{6.40018(\overline\mu^2-l^2),6.40018\overline\mu^2(1-1/j)^{j-1}/j\}$ with $0^0=1$. Choose nonnegative binary weights
$$
 w_{j0}\le6.40017(1-2\overline\mu)\psi(u_j),\qquad
 w_{jt}\le6.40017\cdot .802\, e^{-u_j} k_t\quad(1\le t\le25).
$$
Indeed VI gives $\theta_j\le\lambda c_2^2<.458$ and $\psi(.458)>.802$ (already by its alternating degree-five polynomial). Thus by VI §3 the affine functions
$$
 B_j(y)=\sum_{t=0}^{25}w_{jt}(y_{j,t}-y_{j+1,t})+d_j,\qquad
 d_j\le\sum_t w_{jt}(\underline c_{j+t}^2-\overline c_{j+1+t}^2)
$$
satisfy $-\epsilon_j\le B_j(y)\le L_j$ with $L_j$ as in VI, declaring $y_{1,t}=0$. For $\epsilon_j$ take the sum with the same weights of the widths of both squared prior boxes, plus the downward slack in $d_j$: the true weighted difference of squared moments is nonnegative. Let $p^-$ be a positive lower bound for $1-e^{-6.40017(\underline\mu^2-h^2)}$, and $m_*=(l+h)/2$. Define
$$
 \begin{split}
 \Pi(y)={}&B_1(y)+\tfrac12 p^- B_2(y)
      +\sum_{j=2}^{90}(B_j(y)^2-\epsilon_j^2)/H^+\\
 &+m_*-\overline\mu+
       \frac{y_{2,0}+\underline c_2^2-m_*^2-(h-l)^2/4}{2m_*}.
 \end{split}                                                       \tag{2}
$$
Then $\Pi(y)\le0$. For the squares use $B_j^2-\epsilon_j^2\le L_j^2$, and the second line is at most $M-\mu$ by $|M-m_*|\le(h-l)/2$. We discarded the nonnegative $p_2\delta_1/2$ in VI. Consequently
$$
 \Phi/(2\lambda)\le E_0+f(y),\qquad f(y)=B(y)-\beta\gamma\Pi(y).     \tag{3}
$$

## 3. Certifying curvature with only two residual coordinates

Take **any** proposed $Y\ge0$ on $I$. Let $\delta=r(y-Y)$, $m_{0i}=\sqrt{n_i^2+Y_i}$. By XXVIII (5) the second-order payment at site $i$ is at least $\eta d_i'\delta_i^2$, where $d_i'$ is no greater than either endpoint value
$$
 \frac{A(u+m_{0i}/2)-b n_i^2/(2m_{0i})}{\eta(u+m_{0i})^2},\quad
 u\in\left\{n_i,\sqrt{\overline m_i^2+n_i^2-\underline c_{s+t}^2}\right\}.
$$
The minimum on the enclosed interval occurs at an endpoint. Put $H_*$ equal to the linear part of $(B_j)_{j=2}^{90}$ divided columnwise by $r_i\sqrt{H^+}$. The quadratic remainder of (3) above its tangent is at most $-\eta\delta^\top D\delta$ with
$$
 D=\operatorname{diag}(d')-Q+(\beta\gamma/\eta)H_*^\top H_* .
$$
The code proposes a symmetric matrix $J$ of order two by a Schur complement, then checks on the **full** 2496-dimensional matrix
$$
 D-E^\top J E\succeq0,\quad E\delta=(\delta_{2,0},\delta_{3,0}).       \tag{4}
$$
No Schur accuracy is assumed. Bound these two coordinates in absolute value by $a_0,a_1$ using
$$
 l\le M\le h,\quad l^2/\overline\mu\le EP^3
       \le h-(\underline\mu-h)^2/(1-\underline\mu),
$$
from Cauchy–Schwarz. Then for $G=\nabla f(Y)$ we have
$$
 f(y)\le f(Y)+G^\top(y-Y)+C,\qquad
 C=\eta\big[(-J_{00})_+a_0^2+2|J_{01}|a_0a_1+(-J_{11})_+a_1^2\big].
                                                                      \tag{5}
$$

## 4. A global nonlinear price on the gradient

Take a free real scalar $\rho$, and set $g=G/\beta-\rho e_{2,0}$ where $e_{2,0}$ is the coordinate vector. We first upper-bound
$$
 \kappa+\sum_i g_i m_{s,t}^2\le E[z\,D_*(z)] .                     \tag{6}
$$
Write $U_s(z)=\sum_t (g_{s,t})_+ z^t$, $a(z)=12.80036/\sqrt{1-z}$. It suffices that the polynomial $D_*$ dominate the **minimum** of
$$
 \begin{split}
 G_1(z)&=\sup_{0\le v\le1}\left[
       a(z)\frac{v}{1+v}+\sum_s U_s(z)(1-v^2)^{s-1}\right],\\
 G_2(z)&=\frac{12.80036}{1+\sqrt{1-z}}+\sum_s U_s(z).
 \end{split}                                                       \tag{7}
$$
Indeed $E[Z\mid z]=z$, and $Z\sqrt{1-Z}/(1+\sqrt{1-Z})=\sqrt{1-Z}-(1-Z)$. With $v=\sqrt{1-Z}$ the expression for (6) is bounded by $E[Z G_1(z)]$. On the other hand, conditional Jensen on $\sqrt{1-Z}$ and $Z^s\le Z$ give the second price at the same $z$. At $z=1$ use the second only. These inequalities apply to the conditional means given $z$, not pointwise for the second price.

**Verifying (7).** At each mesh node bound $G_1$ by the maximum on $v=i/800$ plus
$$
 \frac{a(z)+\sum_s(s-1)U_s(z)}{4\cdot800^2}.
$$
This follows by linear interpolation since the second derivative is bounded below by minus twice the numerator. Both exact $G_j$ are convex in $z$ (for $G_2$ use the positive series of $(1-\sqrt{1-z})/z$). Given any polynomial $D_0(z)=\sum_j w_j z^{j-1}$, bound the excess over $D_0$ on a closed mesh interval $[x,y]$ by
$$
 \min_{j=1,2}\ \max_{z=x,y}\big(G_j^{\rm up}(z)-D_0(z)\big)
   +\frac{(y-x)^2}8\sum_{j\ge3}(w_j)_+(j-1)(j-2)y^{j-3}.            \tag{8}
$$
Here the same price is used at **both** ends of an interval before taking the minimum. Add a nonnegative constant $\epsilon$ bounding all such excesses to $D_0$ to obtain $D_*$. The binary mesh is arbitrary and includes 0 and 1. The bisections near price changes and the linear program proposing $w_j$ do not enter the proof. Set
$$
 V=\epsilon\overline c_1^2+
       \sum_j\max(w_j\underline c_j^2,w_j\overline c_j^2).
$$
Then $E[zD_*(z)]\le V$. Thus on writing $N_i=\underline c_{s+t}^2$,
$$
 \begin{split}
 \kappa+\frac{\Phi}{2\lambda\beta}
 \ \le\ &V+\frac{f(Y)+E_0+C}{\beta}
   -\sum_i\big(g_iY_i+\min(g_in_i^2,g_iN_i)\big)\\
 &+\max\{\rho(l^2-n_{2,0}^2-Y_{2,0}),
           \rho(h^2-N_{2,0}-Y_{2,0})\}.
 \end{split}                                                       \tag{9}
$$
In this last subtraction the **signed** $g$, not its positive part, is used. The verifier tests an upper bound strictly below .74 for (9) on all 30 bins. My maximum after all pads over the last 18 bins was .733177262 rounded up, in $[.395,.396]$. The 12 extra bins below .393 had maximum .738534331 rounded up. This proves the theorem.

## 5. Arithmetic margins

Use the hypotheses of VII and XXVIII, in particular unit roundoff at most $2^{-53}$ for binary64 and $2^{-64}$ for extended precision, ordinary (possibly fused) dot products and correctly rounded square roots. The optimizer outputs $Y,\rho$, the Schur proposal $J$, polynomial coefficients and final mesh nodes denote their exact represented values. None of the routines finding them is required to solve any problem to a certified tolerance. The pricing constants $\beta,\gamma$ are the represented values. Here are error details for the checks, beyond those of VII:

* All moment bounds are as in XXVIII. Each $M$ interval is enlarged by $10^{-12}$ on each side for calculations; the application of XXIX still concerns only the original interval. The interpolated caps are increased by $10^{-11}$, ample for 80 elementary linear interpolation steps on bounded nonnegative data (the actual code uses just one interpolation per index). The power in $u_j$ uses at most 89 multiplications, each base accurate to $2\cdot10^{-16}$, before an outward $10^{-11}$. The scalar $H^+$ gets the same pad. For $k_t$ the arm averages through $t=25$ have error below $10^{-10}$ by VII §3 (using $C=ab/(a+b-ab)$ as multiplier). The functions $\psi(u_j)$ and $e^{-u_j}$ are bounded below by their alternating polynomials of degree five, and $p^-$ by the fourth-order truncation of $1-e^{-x}$ rounded down. Here $u_j<.22$; elementary operations and the 26-term sums in the coefficients and offsets cost below $10^{-12}$ each in absolute error. The downward pads $10^{-10}$ in the weights, $p^-$ and shifts, and upward $2\cdot10^{-10}$ in $\epsilon_j$ cover this, including the shift slack. Treat the resulting weights, offsets, $p^-,H^+,\epsilon_j$ as exact.
* The endpoint formula for $d'$ uses roots in $[.002,.52]$, $m_{0i}\ge n_i$ and $u\ge n_i$; $n_i^2\le u m_{0i}$ gives the uniform positive bound $(A-b/2)u+A m_{0i}/2$. The roots use sums of positive quantities (or $\overline m_i^2+n_i^2-N_i$ with $\overline m_i^2\ge N_i$ and $n_i^2\ge N_i$), so relative error below $10^{-13}$ in the final ratio suffices and follows from those formulas. Even 650 times that relative error fits the downward $10^{-8}$.
* To verify (4), normalize by dividing row and column $i$ by the same binary $h_i\ge1$. For the computed matrix $M'$ after subtracting $10^{-6}I$ in this normalization, the code checks a factor $R$ with $\|\mathrm{fl}(R^\top R)-M'\|_{\infty}<10^{-8}$ (maximum absolute row sum), and computed Gram diagonals below two. Hence exact column norms are below 1.42 by the positive sum dot bound. The Gram evaluation error in row sum is below $5\cdot10^{-9}$ by Cauchy–Schwarz and length 2496. For the original matrix construction $H_*$ has at most two nonzeros per column, 52 per row, entries below 300 in modulus with relative error below $2\cdot10^{-15}$. Products in $(\beta\gamma/\eta)H_*^\top H_*$ use at most two nonzero summands; their **absolute** sums before cancellation are below $.03\cdot2\cdot300^2$ per entry, with at most 104 such entries per row. Even $2\cdot10^{-14}$ times that bound costs less than $2\cdot10^{-8}$ in row sum. Subtraction of $J,Q$, addition of the exact accepted binary $d'$ and the two normalization divisions cost less than $10^{-8}$ more (use $\|Q\|_\infty<4$, $|J_{ab}|<2$, $d'<650$). These residuals fit the $10^{-6}$ margin. The radii $a_i$ are padded upward by $10^{-10}$ on expressions involving only bounded quantities and denominators above .4.
* In (8), powers of $z$ use up to 390 successive multiplications, each absolute error contribution at most $2\cdot10^{-16}$. The $v$ powers in (7) use at most 96 products after forming $1-v^2$ with error below $5\cdot10^{-16}$. The verifier checks $\sum |g_i|<100$, $|w_j|<401$ for 19 monomials and $\sqrt{1-z}>10^{-4}$ at each nonterminal node. Forming $1-z$ directly is exact for $z\ge.5$ and otherwise has relative error below $3\cdot10^{-16}$. Thus (7) at the grid and the degree-389 polynomial each have absolute error below $10^{-8}$: dot lengths at most 96, positive absolute sums at most $130000$ in the first price and 7619 for the polynomial. For the curvature payment in (8), the final grid spacing is at most .00101 by the explicitly generated grid (the nodes themselves are used as binary numbers and the differences are directly checked). The sum before multiplying by the spacing factor is at most $7619\cdot390^2$, so absolute error below $10^{-8}$ after multiplication is ample. The constant excess gets an extra $10^{-6}$. All these tests are for the binary $g$; the next error account handles its difference from the exact gradient.
* Lastly, the calculated $B(Y)$ and each of its first derivatives have absolute errors below $10^{-10}$. For the matrix product use length 2496, absolute row sum below 4, $\sum_i r_i Y_i<1$, $Y_i<.19$. Each component error is below $10^{-12}$ and the final dot adds below $10^{-12}$. The other terms have absolute sums bounded by $\sum r_i^2<26$, with roots between .002 and .52; the derivative uses $(m-n)(3A m-bn)/(2m)$ with $n\le m$. For (2), the absolute sum of the terms forming each $B_j(Y)$ is below 3 by the weight row sum below five and the offset formula, so each error is below $10^{-12}$ even for length 2496. The 89 squares and the gradient of (2) then cost below $10^{-8}$ each before multiplying by $\beta\gamma<.021$ (two nonzero terms per gradient component, $H^+>.14$). Allow $10^{-9}$ total error for $f(Y)$ and each gradient coordinate, hence $3\cdot10^{-6}$ per coordinate of $g$ after division by $\beta>.00039$. For the final gradient error it is important to use the true feasible set, not 2496 independent worst cases: $\sum_i |y_i-Y_i|\le\sum_i (y_i+Y_i)<80$ for the verifier's accepted vectors as detailed below. The remaining scalar expectation, loss (5), and arithmetic of (9) cost below $10^{-6}$ in total by the same dot bounds on the displayed sizes. The overall upper pad in (9) is .00025.

For the last sum bound, $0\le y_{s,t}\le c_{t+1}^2$ and $\sum_{t\ge0}c_{t+1}^2<.41$ by XXVII, so $\sum_i y_i<39.36$. The proposal $Y$ is explicitly checked to have sum below 39 before rounding, hence below 40. Underflow contributions throughout are immaterial even at $10^{-290}$ per small operation. A failure of **any** required test gives no conclusion; in particular there is no dependence on a pattern of active constraints returned by an LP solver.

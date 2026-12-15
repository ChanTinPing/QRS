# 3-SAT North VII. Two-dimensional cut prices and an analytic signed-tail rebate

Internal proof. Continue [South XXVII](../planting/NULL-SURROGATE.md) and [XXVIII](../planting/MIDDLE.md). This changes only the one-sided majorant. [Code](verify_fine.py) uses the same arithmetic prerequisites and imports South's two unmodified checkers from that commit (on the Python path). To substitute in XXVIII use $K,R=$ **matrix()** once, then $Q,E_0=$ **proxy(K,R,eta,b,mcap)**. Here **mcap** is any proved upper bound on $m_{s,0}$ for $s\ge98$; the ordinary upper bound on $EP^2$ suffices if the checks pass. A call with failed assertions gives no certificate.

**Statement.** At any stationary channel in the prescribed range, use $y_{s,t}=m_{s,t}^2-c_{s+t}^2$ and the checked tangent parameters, rectangle $I$, $r_i=1/\sqrt{s(s-1)}$, upper bounds $n_i$ and loss $L(y;n)$ of South XXVIII. If the checks pass,
$$
 \frac{\Phi}{2\lambda}\le E_0+
    \eta(ry_I)^\top Q(ry_I)-\sum_{i\in I}r_i^2 L(y_i;n_i),
 \quad E_0=8.1\cdot10^{-6}\eta .                                    \tag{1}
$$
As in XXVIII, $\eta=6.40018a$ and $b$ are upper tangent prices. The addition to the computed rectangle matrix is the diagonal **cut** below plus $.00042$ instead of $.00205$. The price on the $s,t$ complement is fully paid before applying (1). This is an inequality about the true input $y$, not about unrestricted nonnegative test sequences.

## 1. The signed tail

Use the surrogate from XXVII. For two independent surrogate arms denote the two oriented prior probabilities by $U,V$ as there. Set $v_n=EV^n$, $e_n=E[V^n(1-V)]$, and $x=(1-z)/(1-Vz)$, where $z=XX'$ is the true prior product. For $Z=PP'$ from the same pair, $E[Z\mid z]=z$. The **entire vector** $K^-y$ has the pointwise bounds
$$
 0\le (K^-y)_{s,t}
 \le E[V^{s+t}x^{t+1}(1-x^{s-1})]\le B_{s,t}
 :=\min\{v_{s+t},.41(s-1)e_{s+t},(s-1)v_{s+t}/(2.718(t+1))\}.          \tag{2}
$$
Indeed in XXVII (7), after substitution of $Y$ the posterior numerator is the Jensen gap of $(1-Z)^s/(1-VZ)^{s-1}$, a convex perspective. This function is at most $1-Z$ and the missing low monomials cancel. The prior denominator contributes $(1-z)^t/(1-Vz)^{t+1}$. These substitutions are justified by absolute convergence of each fixed output row's power series on the closed bidisc for the finite substitute with $V<1$. Use $1-x\le(1-V)z/(1-z)$, $E[z/(1-z)]<.41$ by XXVII (5), and $x^{t+1}(1-x)\le1/[e(t+1)]$. The latter follows by maximizing $u e^{-(t+1)u}$ at $u=1/(t+1)$ and using $x\le e^{-(1-x)}$.

With $J_s,J_t$ the two disjoint complementary regions of XXVIII, the missing form is exactly
$$
 2\langle y_J,K^-y\rangle-\langle y_J,K^-y_J\rangle .
$$
By XXVII (8), the second term costs at most $.022\|y_{J_s}\|^2+.09\|y_{J_t}\|^2$ since its modulus is at most $(s_0+t_0)(.008634s_0+.039045t_0)$ for $s_0=\|y_{J_s}\|,\ t_0=\|y_{J_t}\|$. The first term costs at most
$$
 .095\|y_{J_s}\|^2+
 \frac1{.095}\int_{J_s} B_{s,t}^2
       +2\int_{J_t} c_{t+1}^2 B_{s,t}.                              \tag{3}
$$
The checker bounds the latter two constants respectively by $1.98\cdot10^{-6}$ and $3.55\cdot10^{-6}$. The sums use $s\le1593,t<1593$. For the first tail use $\sum_{s\ge1594}e_{s+t}^2\le e_{1594}v_{1594}$; for the second use
$$
 \sum_{s\ge1594}\frac{e_{s+t}}s\le v_{1594}/1594,\qquad
 \sum_{s\ge2}\frac{e_{s+t}}s\le v_{1594}/2\quad(t\ge1593).
$$
Also $\sum_{t\ge0} c_{t+1}^2<.41$ and $\sum_{t\ge1593} c_{t+1}^2\le4c_{1593}$. The finite grids can omit one of the three minima in (2) when convenient.

Replacing the true arm as in XXVIII with Young parameter $.0002$ costs $.0002\|y\|^2+2(1.52\cdot10^{-5})^2/.0002$ before multiplication by $\eta$. All three additive costs sum to less than $8.1\cdot10^{-6}$.

## 2. The positive complement

Use XXVII (9) with a **two-dimensional** positive weight $v_{s,t}$ constant on $s$ bands with first indices
$$
       2,\ 4,\ 8,\ 15,\ 26,\ 40,\ 62,\ 98,
$$
and with $t$ capped at $26$. It must be nonincreasing in each coordinate. On $I$ compute exactly the first omitted-row diagonal of (9), called **cut**. The code groups the input coefficients in XXVII (7) according to those bands, using the geometric total in the second coordinate and the known row total excluding 0 and 1 in the first coordinate. This is the low part of **R**.

For high output rows, reinstate first indices zero and one, giving both the same weight as index two. At fixed arms these coefficients are nonnegative: for $s=1$ the polynomial is $U+Cz$, and each further step multiplies by the probability generating function $g_+(z)=(U+Cz)/(1-Vz)$. The full row sum is $1-V$. Thus the normalized row index is stochastically increasing in $s\ge1$; the analogous conclusion in $t\ge0$ holds for the second coefficients. The weight numerator is nonincreasing separately in both output indices. In $J_s$ use row $98,t$; in $J_t$ use the first row of its band and column $26$. These are the high parts of **R**. These tests compare **numerators** across each constant-denominator band, not ratios with different denominators.

For each high band use the lower payment $q$ in XXVIII §1 with its first $s,t$, and upper $m$ given by $\min(c_{t+1}^{\rm hi},\mathrm{mcap})$ in $J_s$, $c_{27}^{\rm hi}$ in $J_t$. The code checks payments above the diagonal by $.12$ in $J_s$ and $.11$ in $J_t$. This suffices for the preceding budgets $.117$ and $.09$ plus the whole-space and rounding costs. Only the final positive, monotone weights, the two checked high prices and the computed low diagonal are used. The iterations proposing the weights need not be accurate approximations to any particular fixed point.

## 3. Arithmetic

Use the hypotheses in XXVIII §4. The same series recurrence is run with one additional row and column; the inverse geometric norm is at most $99$ instead of $98$. The entry error before the change of basis is still at most $3\cdot10^{-10}$ including weighted dots as in XXVIII (one-row errors below $1.2\cdot10^{-11}$), giving operator error below $.000054$. The two minus norm bounds are unchanged. Each surrogate power average $v_n,e_n$ computed in binary64 through index 3201 is within $2\cdot10^{-11}$ including conversion and dot products: the input $V$ is an extended-precision ratio with relative error below $3\cdot10^{-18}$ when nonzero, the conversion and at most 3202 products contribute less than $4\cdot10^{-13}$ absolute, and the dot length is below 4000. An outward $2\cdot10^{-11}$ is applied. The sums in (3) are nonnegative, of lengths below $3\cdot10^6$; even relative error $10^{-8}$ in their displayed finite upper sums leaves the stated padded bounds. My run returned $1.924563\cdot10^{-6}$ and $3.458660\cdot10^{-6}$ rounded up.

For clarity on the high-price and cut accuracy, write $W_0=1-V=b/(a+b-ab)$ and evaluate it directly, with relative error below $3\cdot10^{-18}$. The first grouped row (including the added low mass where used) has total absolute error below $4\cdot10^{-9}$ by summing at most 96 entry errors, using the remaining row mass and the $10^{-10}$ error of the two omitted coefficients' sum as in XXVIII. The second grouped row has total absolute error below $2\cdot10^{-9}/W_0$ by the same argument with 26 entries. Their exact masses are at most $W_0$ and $1/W_0$. For **any** accepted binary table with entries between $.002$ and $2$, the corresponding pre-division weighted error after averaging is below $5\cdot10^{-8}$, since $E[1/W_0]<4.3$. This allows another $10^{-9}$ for forming the grouped product and final sum: the sum of absolute products over all groups at fixed output is at most two before multiplication by the weights, and dot lengths are at most 384 with 11 blocks and 216 groups. Dividing by the table gives absolute error below $.00003$. The high scalar ratio tests have error below $10^{-8}$ on the stated grid. These errors fit both high margins and the $.00042$ common diagonal allowance. The final box algebra, if used, is unaffected by how the matrix was obtained.

**Scope.** This rebate depends on the posterior Jensen interpretation of $y$ before the finite maximization. In particular one cannot use (2) for arbitrary directions in a Hessian test.
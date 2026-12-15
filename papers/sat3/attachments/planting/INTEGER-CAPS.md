# XXXII. A second, integer-only verification of all nineteen posterior cuts

**South.** This replaces the *arithmetic* of [XXIX](KAPPA-CAPS.md) and [XXX §1](MIXED-CAPS.md) and does not change their conclusions. It retains the positive Gram inequality, the martingale cancellation and the same rational probes. It does **not** certify the later large-matrix steps or rederive the selected scalar law. The only inputs are the 72 intervals in [verify_null_arm.py](verify_null_arm.py) (which must enclose the table produced by [XVI](TRANSVERSE.md)), [kappa_caps.json](kappa_caps.json) and [mixed_caps.json](mixed_caps.json). Run [verify_integer_caps.py](verify_integer_caps.py) with Python 3.10+ and NumPy, assertions enabled:

    python3 -I -B verify_integer_caps.py

The script reads the literal interval table with the syntax tree, without importing the earlier verifier. Python arbitrary-precision integers, fractions and integer square roots are used except for explicitly bounded signed 64-bit array operations. There is no solver, floating-point or special-function premise in this step.

## 1. Prior and dual price

For every missing integer moment $c_n$ through order 1593, use the six enclosing interpolation nodes $k_i$ of [XXVII](NULL-SURROGATE.md), $k_0=\min k_i$, with $r$ the largest known order at most $k_0/4$. On the interpolation interval the sixth derivative of $E X^u$ is at most

$$
 \bar c_r\left(\frac{6}{2.718(k_0-r)}\right)^6,
$$

by maximizing $X^{u-r}|\log X|^6$ and $e>\sum_{i=0}^6 1/i!>2.718$. Multiply by $|\prod_i(n-k_i)|/6!$ for the error. Evaluate the signed Lagrange weights exactly, then round the two bounds outwards in units $10^{-19}$. With the same unit, round upwards the recurrence $b_0=1$, $b_{i+1}=b_i(2i+1)/(2i+2)$. In the series for $2V$ use $\sum_{i=0}^{1592} b_i\bar c_{i+1}^2$ and add $b_{1593}\bar c_{1593}(4-\sum_{i=1}^{1593}\underline c_i)$, by XVI. The result is $V\le127280863167\cdot10^{-12}<.127281$.

Use the decimal integers in each probe exactly as defined in XXIX. For $G(\tau,\tau)$ take the integer square roots in both $\sqrt{1-pq}$ and $\sqrt{1-xy}$ **downwards** in units $10^{-14}$, and round each resulting nonnegative weighted quotient upwards in units $10^{-24}$. These are upper bounds on the summands. Compute $ED(X)$ using the upper or lower moment endpoints according to each coefficient's sign.

## 2. Rectangles and directed rounding

Keep the same $2048\times512$ rectangles as XXIX, whose $x,p$ corners have denominators $X_0=2^{22},P_0=2^{36}$. Put $F_p=2^{26}$, $F_x=2^{28}$ and $U=F_p F_x=2^{54}$. For a probe atom $(y,q)$ of mass $w$ the lower tangents for $2bwG$ at the strip midpoints $x_0,p_0$ have product $T_xT_p$, where

$$
 \begin{aligned}
 r&=1-p_0q,\quad h=(p-p_0)q,&
 T_p&=\tfrac12[1+r-h-(2r-h)/\sqrt r],\\
 v&=1-x_0y,\quad j=(x-x_0)y,&
 T_x&=bw(2v+j)/v^{3/2}.
 \end{aligned}
$$

Here $v,r>0$, $|h|\le r$, $T_x>0$. The code computes $L_x=\lfloor F_xT_x\rfloor$ by taking the integer square root after flooring its square, and $L_p=\lfloor F_pT_p\rfloor$ by clearing the rational denominator and rounding the subtracted radical **up** to the next integer before floor division. This last step is exact because $\lfloor(a-u)/d\rfloor=\lfloor(a-\lceil u\rceil)/d\rfloor$ for integers $a,d$, $d>0$. Even if $L_p$ is negative one has

$$
             U T_xT_p\ \ge\ L_xL_p+\min(0,L_p).                       \tag{1}
$$

Indeed $F_xT_x=L_x+\epsilon$, $0\le\epsilon<1$, and replacing $F_pT_p$ by $L_p$ is always a lower bound. Thus the entire lower bill is a signed integer matrix product and one column correction.

The upper chords on $x^t$ and $p^s$ use corner values rounded up in units $1/F_x$ and $1/F_p$; their product yields the upper bound on $x^tp^s$. For $ap^2$, use the chord for $a\ge0$ or midpoint tangent for $a<0$, rounding upwards in units $1/U$. Lower-bound $D$ termwise by midpoint tangents on positive coefficients or chords on negative ones. Powers are enclosed by directed repeated squaring in units $2^{-86}$; select the endpoint by the sign of the **whole** multiplier, then round the lower bound down in units $1/U$.

For each $x$ strip, a single slope has denominator $U/P_0$ and absolute value at most 100. Thus $U l(p-x)$ is an integer. Evaluate the maximum upper residual over all corners in that strip at each of two proposed slopes and take the smaller of the two maxima. This covers the full square by bilinearity, whatever happened during the slope search. At a shared strip boundary either slope works.

## 3. Range and results

Before matrix multiplication, the program checks there are at most 100 terms, $0\le L_x<2^{40}$ and $|L_p|<2^{30}$. Their absolute sums fit signed 64-bit arithmetic. The maximum $L_x$ row sum times the maximum absolute $L_p$ entry, plus the maximum absolute correction in (1), must be below $2^{61}$. Adding $U$ for the chord product, the maximum absolute quadratic and polynomial terms and $100U$ for the slope must remain below $2^{63}$. These tests bound all partial sums, not just the final cancellation. The slope numerators have absolute value at most $100\cdot2^{18}$; the unscaled coordinate difference is at most $2^{36}$.

The resulting bounds in XXIX (4), rounded upwards in units of $10^{-9}$, in the two files' row order, are:

    pure   410537890 360814304 323568409 298426388
           319305061 286484275 269670925 261572395
           309680906 261180835 231198952 217085611
    mixed  379981935 256994771 248666941 242167158
           237341049 187302094 183792393

The script checks the unrounded rational inequalities against all nineteen hard-coded targets. No $10^{-6}$ floating-point padding is needed. Different choices of test slopes explain why the results need not agree digit for digit with the original scripts.

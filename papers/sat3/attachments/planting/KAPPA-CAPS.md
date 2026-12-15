# XXIX. Cutting planes on posterior channels: high-moment caps at a specified moving price

**South, internal draft.** This is independent of stationarity. Let $X$ have the selected scalar law of [XXVI](ONE-CHANNEL.md), [XVI](TRANSVERSE.md), and let $P\in[0,1]$ satisfy $E[P\mid X]=X$. Write $m_s=EP^s$, $c_s=EX^s$, $z=XX'$, $Z=PP'$ with the prime denoting an independent copy. We use the moving price of [North V](../estimates/MIXED-SQUARE.md):
$$
     \kappa=2\lambda E\frac{\sqrt{1-Z}-(1-Z)}{\sqrt{1-z}}.
$$
For **any** posterior with $\kappa\ge .74$ the following are strict upper bounds. Rows are cumulative.

| Additional condition | $m_2$ | $m_5$ | $m_{10}$ | $m_{20}$ | $m_{40}$ | $m_{80}$ |
|---|---:|---:|---:|---:|---:|---:|
| none | .411 | .361 | | | | |
| $m_2\ge.383$ | | | .324 | .299 | | |
| $m_2\ge.393$ | | | .320 | .287 | .270 | .262 |
| $m_2\ge.403$ | | | .310 | .262 | .232 | .218 |

The actual conclusion is stronger. For each populated entry $B$ with row condition $m_2\ge M$, write $(i,j)$ for fields 4 and 5 of the corresponding record in [kappa_caps.json](kappa_caps.json), and $a=i/10^{10}$, $b=j/10^{10}$. Then **without either of the two restrictions**, one has
$$
       m_s + a(m_2-M) + b\,\frac{\kappa-.74}{12.80036}<B.             \tag{1}
$$
Thus one can change the price, or trade second moment against higher moments. The verifier is [verify_kappa_caps.py](verify_kappa_caps.py), requiring [verify_null_arm.py](verify_null_arm.py) for the scalar moment enclosures, Python 3, NumPy on x86-64, python-flint 0.9.0 and assertions enabled.

## 1. A one-point certificate for a two-copy functional

Define
$$
  G((x,p),(y,q))=\frac{(1-\sqrt{1-pq})^2}{2\sqrt{1-xy}},
  \qquad V=E\frac{z}{2\sqrt{1-z}},\qquad \gamma=\mathcal L(X,P).
$$
The kernel $G$ is positive semidefinite: the numerator divided by two is $1-pq/2-\sqrt{1-pq}$ and both factors have power series with nonnegative coefficients. Hence
$$
   \kappa/(2\lambda)=V-G(\gamma,\gamma)
          \le V+G(\tau,\tau)-2G(\gamma,\tau)                         \tag{2}
$$
for any positive finite probe measure $\tau$ on this square supported at first coordinates bounded away from one. We use the same $G$ for its bilinear integral. Indeed $E[Z\mid X,X']=z$; convergence is justified by $E(1-X)^{-1}\le5$ from XVI and bounded numerators. One may first truncate both series in the nonnegative Gram before passing to the limit. The probe need not be normalized or have the specified marginal. Retaining the product structure in (2) rather than optimizing the distribution of $Z$ conditional on $z$ is important.

The verifier checks $V<.127281$ by summing $2V=\sum_{r\ge0}b_r c_{r+1}^2$, $b_r=\binom{2r}r/4^r$, through $r=1592$. The remaining sum is at most $b_{1593}c_{1593}(4-\sum_{r=1}^{1593}c_r)$ by monotonicity and XVI. We use the moment boxes including interpolation of [XXVII](NULL-SURROGATE.md).

It now suffices to exhibit an ordinary polynomial $D$, a bounded function $l$ and a constant $\epsilon$ such that **everywhere** on the square
$$
      p^s+a p^2-2b\,G((x,p),\tau)
          \le D(x)+l(x)(p-x)+\epsilon .                             \tag{3}
$$
Take expectations, use the martingale condition to cancel the slope, and substitute (2). The resulting upper bound for the left side of (1) is
$$
  ED(X)+\epsilon-aM+
       b\left(.127281+G(\tau,\tau)-\frac{.74}{12.80036}\right),      \tag{4}
$$
because $2\lambda\le12.80036$, $\kappa\ge0$ and $a,b\ge0$.

**How the probes were found, not used to validate them.** Discretize one copy and keep the exact row mass and conditional mean on the trial grid. Optimize the target linearly, adding a new supporting halfspace (2) each time the optimum exceeds the allowed energy. Average the probes with the dual weights from these cuts; positive semidefiniteness makes this at least as strong as the averaged inequality. Fit $D(x)$ from above to the concave envelope in $p$ read at $p=x$. Neither the trial grid for $X$ nor any optimization solver is trusted for the proof.

## 2. Whole-square verification

Each record has fields $[s,1000 M,740,i,j,\mathrm{trial},\mathrm{poly}]$. A triple $[u,v,w]$ in the trial means a mass $w/10^{12}$ at $(u/10^{14},v/10^{14})$. A pair $[k,r]$ in the polynomial means the coefficient $r/10^{12}$ of $x^k$. The script checks the 12 claimed rows, not input-provided targets.

Take grids $x=1-(1-j/2048)^2$ and $p=1-(1-j/512)^4$, with both endpoints included. On each rectangle:

1. Upper-bound $p^s+a p^2$ by its chord. Lower-bound each positive term of $D$ by its tangent at the strip midpoint, each negative term by its chord.
2. For each probe atom $(y,q)$ the two factors of $G$ are convex in their respective arguments. Use lower tangents at the two midpoints. The first tangent to $(1-xy)^{-1/2}$ is positive: at the left endpoint its correction relative to the value at the midpoint has magnitude at most $1/2$. Thus the product is a valid lower bound, even if the second tangent is negative.
3. Choose a single slope $l$ per $x$ strip, independent of $p$, and evaluate all four corners of this **bilinear** upper residual after subtracting $l(p-x)$. The maximum bounds the residual on the entire rectangle. The code finds a test slope by bisection, but the final direct test is valid for any such choice. Assign either strip's slope at a shared endpoint. The number "peak" is the largest tested residual.

For each record the script requires (4) with the computed peak, after adding a further $10^{-6}$ to that bound, to be below the target. In my run the unpadded bounds in script order were approximately .41055203, .36082548, .32357420, .29843007, .31931013, .28648598, .26967283, .26157332, .30968535, .26118068, .23120837, .21708547.

## 3. Error margins

Use the same IEEE conventions as [XXVIII](MIDDLE.md) §4, no reduced precision, basic arithmetic and square roots to nearest. The dyadic grids, their midpoints, differences and the proposed slopes are exact or can be treated as their represented values (the grids and their midpoints here are exactly representable). The final check does not rely on the bisection decisions being accurate.

* The proxy coordinates and masses are formed in extended precision, unit roundoff at most $2^{-64}$. All their integer numerators are exactly representable. We have $y<.9999$, and if $q<1$ then $1-q\ge10^{-14}$. The latter separation bounds the derivative of $\sqrt{1-qq'}$ by $5\cdot10^6$ except at a pair of exact ones, handled exactly. The product weights sum to less than 1.03 and $(1-yy')^{-1/2}<100$. In fact every nonunit $q$ in the data has $1-q\ge10^{-4}$ (direct comparison of the listed integers). This sharper directly readable bound gives error below $10^{-12}$ on the scalar $G(\tau,\tau)$ including accumulation and decimal conversion, as used in (4): the square-root error is below $2\cdot10^{-17}$, and the other factor has relative error below $3\cdot10^{-15}$. There are fewer than $10^4$ products.
* For the second tangent put $r=1-p_{\rm mid}q\ge 2^{-37}$ and $h=q(p-p_{\rm mid})$; $|h|\le r$. Its formula is $(1-\sqrt r)^2/2+h(1/\sqrt r-1)/2$. Even allowing $4\cdot10^{-19}$ absolute error in $r$, the resulting absolute error is below $10^{-12}$ using $|h|\le r$. For the first tangent the denominator base is at least $10^{-4}$, so its relative error is below $10^{-13}$. The mass sum is below 1.01. The sum of products uses fewer than 100 binary64 multiplications and additions per dot after conversion (each kind counted separately); its absolute error before multiplying by $2b$ is below $3\cdot10^{-10}$.
* The polynomial coefficient absolute sum is below 600. All powers are by repeated squaring in extended precision with exponent at most 1593. Relative power error is below $3\cdot10^{-16}$ away from underflow; in the tangent multiplier $x_{\rm mid}+k(x-x_{\rm mid})$ one can directly allow absolute size 3 since the largest strip width is below .001. Underflow contributions are negligible even at an absolute $10^{-290}$ per near-underflow operation. Thus polynomial evaluations have error below $10^{-10}$. The remaining binary64 operations with $|l|\le100$, $2b\le30$ and the above sizes bring total error below $10^{-7}$ on the peak, comfortably within the stated padding. The polynomial expectation and prior price in (4) use outward Arb arithmetic.

This lemma uses the selected prior and the martingale constraint only. It does not presume, or prove, that every stationary posterior satisfies either side of the price split.

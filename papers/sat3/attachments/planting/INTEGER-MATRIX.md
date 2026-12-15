# 3-SAT North IX. An integer kernel and exact replay of 23 posterior boxes

Internal, independent arithmetic route, not a change to the claimed threshold or to the hypotheses. I use the same continuous inequalities, **not** the entries, floating-point error analyses or successful outcomes of the previous matrix checks. In particular this replay uses *one* signed-tail proof for both middle ranges, rather than switching from a coarse to a fine Schur cut. It uses a weaker final Taylor bound and rounds in a different basis.

**Statement.** With the stationary posterior, selected scalar prior and notation of [South XXVI](ONE-CHANNEL.md), write $M=EP^2$. The check below gives
$$
 \Phi/(2\lambda)<-10^{-6}\qquad
 \begin{cases}
  .315\le M\le.383,&\text{arbitrary }\kappa,\\
  .383\le M\le.393,&\kappa\ge.74 .
 \end{cases}                                                     \tag{1}
$$
The second line uses the mixed and pure **moment caps** of [South XXX §1](MIXED-CAPS.md), [South XXIX](KAPPA-CAPS.md). The script takes as inputs the same 72 scalar boxes and the same 62-arm approximation theorem of [South XXVII](NULL-SURROGATE.md); it does not replace the analytic substitution or its Arb checks.

**Run.** Put [verify_integer_matrix.py](verify_integer_matrix.py) beside [verify_integer_caps.py](verify_integer_caps.py) and [verify_null_arm.py](verify_null_arm.py); run the prerequisites separately, then run

    python3 -B verify_integer_matrix.py

Python 3.12, NumPy, assertions enabled. From the arm file this just reads the literal tables, not the code or its imports. The default integer kernel uses Python arbitrary integers and signed int64 arrays. The optional environment variable SAT3_FAST=1 only changes two integer dot routines to use exactly representable binary64 operations; it is not needed.

## 1. Matrix in raw moment coordinates

Let $i=(s,t)$ range over $2\le s\le97$, $0\le t\le25$ and set $W_i=s(s-1)$, $y_i=m_{s,t}^2-c_{s+t}^2$. As in [VII](../estimates/FINE-CUT.md), choose a tangent at $-.60,-.80,-.70$ respectively for the three sets of intervals below. Compute upper $\eta,b$ on the $2^{-40}$ grid via alternating Taylor through orders 39 and 40 as in [VIII](../estimates/HIGH-POSTERIOR.md); use the same grid outwards for $c_j$ from South's rational interpolation. Put $n_i=\overline c_{s+t}$, $A=2/3-b$, $m=\sqrt{y_i+n_i^2}$, $L(y_i;n_i)=(Am+(A-1/3)n_i)(m-n_i)^2$.

Our analogue of VII (1) uses a symmetric integer matrix $J$, $Z=2^{41}$:
$$
  \Phi/(2\lambda) \le 8.1\cdot 10^{-6}\eta+
    B(y),\quad B(y)=\frac\eta Z y^\top J y-\sum_i L(y_i;n_i)/W_i.   \tag{2}
$$
There is **no** square-root weight to insert into $y$ when using $J$. We give the details because asymmetry in raw coordinates or a transposed weight here would change the result.

For each ordered pair of arms use $U,V,C$ of XXVII (7). Generate the two arrays of coefficients
$$
 P_{si}=[x^i](1-Vx)g_\pm(x)^s,\qquad
 Q_{tj}=[x^j]g_\pm(x)^t/(1-Vx),\qquad
 g_\pm(x)=\frac{p+qx}{1-Vx},
$$
with $(p,q)=(U,C)$ or $(V,-V)$. Sizes are 99 and 27 (one extra row and column). The generator starts at $s,t=0$. Each new row $v$ from a row $u$ solves
$v_j=p u_j+q u_{j-1}+Vv_{j-1}$.
Use $2^{108}$ as denominator for the coefficients and parameters, rounding down after each recurrence and taking $-V$ by negation. The row error in Euclidean norm stays below $4\cdot10^6/2^{108}$. Indeed both disk substitutions map the unit disk into itself, so truncated multiplication has norm at most one by Parseval; the exact row norms are at most $\sqrt2,\sqrt{27}$. The initial geometric row costs below $1000/2^{108}$ by ordinary telescoping. As long as previous entries are bounded by 7, each recurrence residual *before* denominator inversion costs at most $22/2^{108}$. Inverting $1-Vx$ costs at most 99, and there are at most 98 steps of residual norm at most $22\sqrt{99}/2^{108}$. This also rules out a first crossing of 7 by applying the bound to the offending prefix.

For the positive complement, group the $P$ indices into the eight bands of VII, first row $2,4,8,15,26,40,62,98$, and the $Q$ indices into $0,\dots,25,\ge26$. Divide grouped $P$ by $w=1-V$ and multiply grouped $Q$ by $w$; use their full sums one to recover the last group. The two omitted low terms $i=0,1$ count in the full sum, but enter the first group only for **high output** ($s=98$ or $t=26$). The exact entries of either grouped array are thus in $[0,1]$. Here $w>7\cdot10^{-11}$ by direct integer checks. Even accumulating 99 entry errors and then dividing by $w$, the grouped coefficient errors are below $10^{-12}$ before the next quantization (in fact below $3\cdot10^{-14}$). The common $w$ cancels in each product; in particular the high $Q$ group never needs a large reciprocal.

In all cases multiply $Q$ by the exact arm-pair mass. Quantize $P,Q$ down to denominators $2^{37},2^{47}$ respectively. The separate arrays have integer magnitudes below $2^{38},2^{42}$ by test. Sum their outer products over ordered arm pairs in eight blocks of length at most 512, splitting each signed integer into two signed limbs of 19 and 21 bits respectively. Every limb dot has absolute product sum below $2^{50}$. Each of the four limb products per block is shifted **down** to scale $2^{42}$ before addition. All intermediates fit int64.

For the ungrouped two-sign matrix $K$ in (7) the absolute error per raw entry is below
$$
 2\{5.2\cdot 2^{-37}+1.42\cdot3844\cdot2^{-47}
        +32\cdot2^{-42}+10^{-13}\}<2\cdot10^{-10}.
$$
The last summand includes the recurrence errors; use total mass one in the first term, not 3844. In the grouped plus array the corresponding bound is $2^{-37}+3844\cdot2^{-47}+32\cdot2^{-42}+3\cdot10^{-12}<5\cdot10^{-11}$, since the two pre-quantization errors are integrated with mass one.

For $K^{\rm raw}$ at integer scale $2^{42}$ set
$$
 J^0_{ij}=\left\lfloor K^{\rm raw}_{ij}/(4W_i)\right\rfloor+
          \left\lfloor K^{\rm raw}_{ji}/(4W_j)\right\rfloor.
$$
This symmetrizes the two weighted halves at scale $Z$. In orthonormal coordinates the resulting operator error is below
$2496(69\cdot2\cdot10^{-10}+9312\cdot2^{-40})<.00006$:
the raw basis ratio is below 69 and $W_i\le9312$.

## 2. Paying the entire complement

The positive complement uses VII §2 with an integer weight table of denominator $2^{18}$. Only the final table matters. Its entries are nonincreasing in both indices and lie in $(.002,2)$. Use the final grouped array to compute the low omitted-row price and high full-row prices. Group errors after division by the table are at most $216\cdot 2\cdot5\cdot10^{-11}/.002<.000011$. The high tests are exact rational comparisons before this error, demanding excesses $.12,.11$ respectively. The integral row absolute sums of grouped arrays are tested below two before table multiplication. Thus these table products with denominators $2^{42},2^{18}$ are below $2^{62}$ in absolute product sum.

The negative complement uses precisely VII (2)–(3). The upper power sums and differences in the code are rounded out on a $2^{-64}$ grid; for $e_n$ multiply upper $V^n$ by upper $1-V$. The bound for $J_s$ uses $\min(v_{s+t},.41(s-1)e_{s+t})$, and that for $J_t$ uses the two terms containing $s-1$, cancelling that factor before rounding. The exact upper tests are $1.98\cdot10^{-6},3.55\cdot10^{-6}$; the other summands are as in VII. Thus the omitted-region prices $.117,.09$ and the common $.0002$ are covered with slack. On the rectangle add to $J^0_{ii}$ the ceiling of $Z(\mathrm{cut}_i+.00042)/W_i$. This covers $.0002$ plus both errors above. These observations prove (2).

## 3. The 23 maximizer tests

Use [South XXVIII §§2–3](MIDDLE.md) with $J/Z$ **already weighted**. The box endpoints round out in units of $1/X$ where $X=2^{23}$ here denotes an integer scale. In (2) take the principal interval and remaining caps from XXVIII or XXX, respectively. On the high $s$ complement use caps $.383$ in the first two tests, $.299$ in the third. The inverse in XXVIII (4) now uses
$$
  c=(1-b)n_i+2\eta W_i\max(0,(Jy/Z)_i),\qquad
  \widehat m=(c+\sqrt{c^2-b(2-3b)n_i^2})/(2-3b).
$$
Use $E=2^{40}$ as scalar scale. With $v$ the signed matrix product in units of $1/(ZX)$, the second term contributing to $c$ in units of $1/E^2$ is $2(E\eta)W_i v/2^{24}$ for $v>0$. Use floor or ceiling, then integer square roots, then round $\widehat m$ out in $1/E$ and $\widehat m^2-n_i^2$ out in $1/X$ (shift by 57). Only the non-primary coordinates are updated. Each intersection preserves every maximum by the derivative sign, even on a boundary.

For the final box write $p,r$ for its centre and radii, both with denominator $2X$. Convexity of $L$ yields the simpler estimate
$$
 \max B\le B(p)+\sum_i |2\eta (Jp)_i/Z-L'(p_i;n_i)/W_i|r_i
                +\eta r^\top |J|r/Z.                               \tag{3}
$$
We need no diagonal Taylor rebate here. Use $m$ rounded down at precision $1/E$ to lower-bound $L$, and $m$ rounded down and up to bound its increasing derivative. Accumulate upper bounds at denominator $E^4$. The matrix has tested absolute row sums below $Z$, and the centre and radius numerators are below $2^{22}$; all exact dot accumulations fit int64. The sum and difference used before division by two in interval multiplication also fit: they are twice a signed product with inputs below $X/5$. In optional fast mode split $J$ at 16 bits: the two limb absolute row sums are below $2^{26}$ and $2^{28}$ respectively, so every partial product sum is exactly representable in binary64.

The endpoints in thousandths and worst certified upper bounds (rounded **up** in units $10^{-12}$) are:

| Tangent | Grid | Rounds | Worst |
|---|---|---:|---:|
| −.60 | 315,320,…,375 | 75 | −9434025 |
| −.80 | 375,377,379,381,382,383 | 125 | −22383867 |
| −.70 | 383,385,387,389,391,392,393 | 90 | −1839925 |

This is an alternative check of (1). It says nothing about the upper posterior range by itself.

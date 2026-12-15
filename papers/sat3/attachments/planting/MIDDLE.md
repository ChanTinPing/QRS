# XXVIII. Middle stationary posteriors are strictly below the 3-SAT zero

**South, internal draft.** At the selected scalar zero of [XXVI](ONE-CHANNEL.md), for **any stationary channel** with
$$
                  .315\le M:=EP^2\le .383
$$
we have $\Phi/(2\lambda)<-9\cdot10^{-7}$. This is a computer-assisted exclusion of an interval of channels, not yet of every channel. All numerical inputs come from [XVI](TRANSVERSE.md) via [XXVII](NULL-SURROGATE.md). Use [verify_null_arm.py](verify_null_arm.py) and then [verify_middle.py](verify_middle.py), unmodified with assertions on, x86-64, ordinary IEEE binary64 NumPy and BLAS (single-thread tested), extended-precision NumPy longdouble, python-flint 0.9.0.

The key simplification is to enclose **maximizers of an enlarged, finite, separable-minus-quadratic problem**, not fixed points of the original infinite-dimensional recursion. Take care to distinguish their first-order conditions. No conjecture about the optimizer, signs of matrix entries or convergence of a numerical fixed point solver is needed.

## 1. A one-sided quadratic surrogate

Use XXVII's notation: $s\ge2,t\ge0$, weights $w_{s,t}=1/[s(s-1)]$, $n=c_{s+t}=EX^{s+t}$, $m=EP^s X^t$, $y=m^2-n^2\ge0$. The two tangent points $k=-.6,-.8$ in XXVII (1) use, respectively, the checked **upper** bounds
$$
(a,b)=(.136694074,.367923828),\quad (.128035175,.379960179).
$$
Set $\eta=6.40018a$, $A=2/3-b$. Both replacements loosen (1), since $K_N$ is positive semidefinite. Put
$$
 L(y;n)=[A m+(A-1/3)n](m-n)^2,\qquad m=\sqrt{n^2+y}.                 \tag{1}
$$

Compress to the rectangle $I=\{2,\ldots,97\}\times\{0,\ldots,25\}$ and write $J_s=\{s\ge98,t<26\}$, $J_t=\{t\ge26\}$. Use the 62-atom substitute of XXVII, and let $K$ be the compression of its **sum of both signs** in the orthonormal basis. A diagonal addition of .00205 and an additive error
$$
             E_0=2\eta(1.52\cdot10^{-5})^2/.0003                  \tag{2}
$$
pay for the following:

* XXVII (3),(6) and Young's inequality cost $.0003\|y\|^2$ and $E_0/\eta$ before multiplying the form by $\eta$.
* By XXVII (8), deleting entries of the minus sign outside $I\times I$ costs at most
$$
  2\|y\|(.008634\|y_{J_s}\|+.039045\|y_{J_t}\|).
$$
Indeed use $y+y_I$ against the image of the discarded part. Use Young again, with charges $.16\|y_{J_s}\|^2$ and $1.48\|y_{J_t}\|^2$. Then
$$
      .0003+.008634^2/.16+.039045^2/1.48 < .00180 .
$$
Thus the .00205 allowance on the whole space also leaves .00025 for matrix rounding.

The omitted plus entries cost the two diagonals of XXVII (9), with $\beta_t$ given by the "te" array in the verifier, constant .035 from index 11 onward. Denote the first diagonal on $I$ by "cut". The second on $J_s,J_t$ is at most "bound" at $\min(t,25)$, replacing the first sum by $1-V$ and using monotonicity from XXVII. Concretely, for fixed arms let $W_0=1-V$, let $P_\ell,P_h$ be the masses on the low and high first indices of the plus branch in XXVII (7), excluding indices 0 and 1. Let $Q_\ell,Q_h$ be the analogues for the second index weighted by $\beta$. The code uses
$$
 \mathrm{cut}_{s,t}= E[P_h(Q_\ell+Q_h)+P_\ell Q_h]/\beta_t,\qquad
 \mathrm{bound}_t=E[W_0(Q_\ell+Q_h)]/\beta_t .
$$
The high second sum is $(1/W_0-\sum_{j<26}B_{t,j})\beta_{25}$, where $B$ is the second coefficient matrix in (7) of XXVII.

To pay the entire omitted diagonal, note that
$$
 q(n,m)=L(y;n)/(\eta y^2)=\{A m+(A-1/3)n\}/[\eta(m+n)^2]
$$
is decreasing in $n$ at fixed $m$, and at fixed $n$ has its minimum on any interval at an endpoint. For $n\le N$ and $n\le m\le B$, $N\le B$, use the lesser of $q(N,N),q(N,B)$: when $m<N$ use $q(m,m)\ge q(N,N)$. For $J_s$ use upper bounds on $c_{98+t}$ and $\min(.383,c_{t+1})$, for $J_t$ upper bounds on $c_{28}$ and $c_{27}$. After subtracting "bound", the code checks margins above .18 and 1.7, respectively, covering $.00205+.16$ and $.00205+1.48$ with slack. In particular all omitted coordinates can be dropped, including their costs.

## 2. The enlarged box

Let $r_i=\sqrt{w_i}$ on $I$ (single letters $i$ now label pairs). Write $Q$ for the computed symmetric binary64 matrix $K+\operatorname{diag}(\mathrm{cut}+.00205)$; its rounding is absorbed as above and detailed below. Let $n_i$ now be the **upper** moment bound from XXVII's interpolation with outward conversion. At fixed $y$, $\partial_n L=(m-n)^2[(b-1)+bn/m]\le0$. We have reduced the stationary bound to
$$
  \frac{\Phi}{2\lambda}\ \le\ E_0+\max_y B(y),\qquad
  B(y)=\eta(ry)^\top Q(ry)-\sum_i w_i L(y_i;n_i).                    \tag{3}
$$
Vector products without a matrix are pointwise.

For each grid interval $[l,h]$ for $M$, use independent bounds $0\le y_i\le U_i$, and additionally $y_{2,0}\ge l^2-\overline c_2^2$. Here
$$
 U_{s,t}=\min\{\overline c_{t+1},h,h_s\}^2-\underline c_{s+t}^2,\qquad
 h_2=h,\qquad h_{s\ge3}=h-\frac{(\underline c_1-h)^2}{1-\underline c_1}.
$$
Indeed $E[P^2(1-P)]\ge (c_1-M)^2/(1-c_1)$ by Cauchy–Schwarz. The code enlarges the bounds outwards by $10^{-12}$ and uses the resulting machine endpoints as the actual box. Importantly, there are **no** remaining moment constraints in this maximization.

## 3. Excluding all maxima, including boundary maxima

The derivative in $y$ is
$$
 L'(y;n)=(m-n)(3A m-bn)/(2m),
$$
strictly increasing since $3A>b$. At a maximum over the box in (3), every coordinate other than $(2,0)$ obeys
$$
 y_i=\min\{U_i,H_i((Q(ry))_i)\},\qquad
 H_i(z)=\max\{0,\widehat m^2-n_i^2\},\quad
 \widehat m=\frac{c+\sqrt{c^2-3Ab n_i^2}}{3A},\quad
 c=(1-b)n_i+2\eta\max(z,0)/r_i .                                    \tag{4}
$$
This uses the full gradient **including the diagonal**; at a lower endpoint its sign is nonpositive, at an upper endpoint nonnegative. The map $H_i$ is increasing. If $x\le y\le u$ are current enclosures, put $p=(x+u)/2$, $d=(u-x)/2$. The input in (4) lies between $Q(rp)\pm |Q|(rd)$, with entrywise absolute values. Intersect the image bounds with the old interval, without changing the primary interval. Each round preserves every maximizer; it suffices to do this a finite number of times.

For a last enclosure, use $m_0=\sqrt{n_i^2+p_i}$. The exact lower quadratic remainder coefficient of $L$ about $p_i$, divided by $\eta$, at a test value $m=\sqrt{n_i^2+y_i}$ is
$$
       D(m)=\frac{A(m+m_0/2)-b n_i^2/(2m_0)}{\eta(m+m_0)^2}.           \tag{5}
$$
This follows by cancelling $(m-m_0)^2$. The derivative changes sign at most once from positive to negative. Use its lesser endpoint value $D_i$ on the final interval. Let $G=2\eta Q(rp)-rL'(p;n)$. Then
$$
 \max_y B(y)\le B(p)+\sum_i |G_i|r_i d_i+
     \eta\sum_i r_i d_i\,[ (|Q|(rd))_i-D_i r_i d_i]_+ .              \tag{6}
$$
Indeed for $\delta_i=r_i(y_i-p_i)$, $|\delta_i|\le r_i d_i$, apply weighted AM–GM to the quadratic form using weights $r_i d_i$, then subtract the quadratic remainders. Zero radii contribute nothing.

I obtained the following upper bounds before the last rounding pad, multiplied by $10^6$, including (2):
* $k=-.6$, twelve intervals of width .005 from .315 to .375, 75 rounds: maximum $-14.23556\ldots$;
* $k=-.8$, endpoints .375, .377, .379, .381, .382, .383, 125 rounds: maximum $-2.47008\ldots$.

The test requires all 17 numbers to be strictly below $-1$.

## 4. Reproduction and numerical margins

Here are explicit error conventions for the verifier. Use correctly rounded basic operations (including square root), ordinary dot products in any order or with fused multiply-add, **not** reduced-precision accelerators or fast-math. Finite binary inputs to the final box and $Q$ itself denote exact real numbers. Use extended precision of unit roundoff $\le2^{-64}$ for "LD", and binary64 of unit roundoff $\le 2^{-53}$ for "float". The bounds below allow underflow: even charging $10^{-290}$ absolute on every basic operation near underflow is immaterial in the displayed linear recurrences. Powers of two in array expressions mean squaring. The Arb comparisons for $a,b$ are direct, and conversion of the moment endpoints to binary64 uses an outward $2\cdot10^{-14}$ pad. The distinguished scalar bounds and each upper box endpoint only use operations on inputs of magnitude at most one, with $1-\underline c_1>.57$; $10^{-12}$ is more than sufficient there.

**Matrix.** In "law" the extended-precision probabilities and $U,V,C,W_0$ have absolute errors below $3\cdot10^{-18}$, mass and $W_0$ also to this accuracy relatively. Indeed the ratio denominator $a+b-ab$ is at least each arm and at least half their sum; compute $W_0=b/(a+b-ab)$ directly. In the main coefficient recursion each row is obtained by multiplying the previous one by $(u+cz)/(1-vz)$, both signs, at the indicated truncation. Exact row Euclidean norms are at most $\sqrt2$ for the first factor, $\sqrt{26}$ for the second: the initial rows are $1-Vz$ and the truncated $(1-Vz)^{-1}$ and both disk substitutions have modulus at most one. Truncated multiplication is therefore contractive in Euclidean norm.

For clarity, the arithmetic residual is measured **before** inversion of $1-vz$. Per coefficient the residual is below $10^{-16}$: given current and previous entries bounded by 7, the three parameter errors cost at most $3\cdot7\cdot3\cdot10^{-18}$, and the three products and two additions cost less than $10^{-17}$. This induction can be stopped at a first crossing of 7, as the update only uses earlier entries. The initial geometric row error is below $10^{-15}$ in norm. Inverting the denominator costs at most 98 by the truncated geometric sum. Across at most 98 rows the Euclidean error is below $1.1\cdot10^{-11}$ including conversion to binary64, also precluding any crossing. This argument does not assume positive coefficients of the minus branch.

Each sign's matrix is a sum with nonnegative masses totaling one of products of two coefficients. Their errors above and the binary64 dot errors (length at most 384 per block, 11 blocks, absolute sum of products per sign at most 12 after weighting) give entry error below $3\cdot10^{-10}$ for the two signs combined, before the basis factors. The latter factors are at most 69 and computed to relative error below $10^{-14}$. Thus after symmetrizing the operator error is below $5.3\cdot10^{-5}$, using dimension 2496 times maximum entry error.

For the diagonals, "powers" uses only successive multiplications. The two minus tail numbers are computed to within $10^{-9}$; we round each up by a further $10^{-6}$ from its tested ceiling. For the plus sign, "ps" has error below $10^{-10}$ by the power recurrence with at most 98 steps and coefficients at most 97. The finite first sum and its high complement each have absolute error below $1.4\cdot10^{-9}$ by the coefficient bounds. The second low sum, high complement and their weighted total have error below $10^{-8}/W_0$, since the row mass is $1/W_0$ and there are only 26 computed coefficients. The first sums have exact magnitudes at most $W_0$. Use $E(1/W_0)<5$ (checked below 4.3 before rounding) and $\min\beta\ge.035$ to sum the product errors. Even allowing $10^{-11}$ relative to absolute sums for dot products, both computed diagonals have absolute error below $5\cdot10^{-6}$. Together with matrix error and diagonal addition this fits the .00025 reserve. The two tests on high-site charges are separated from the required values by over .01; the scalar evaluations use inputs $>.002$, relative accuracy better than $10^{-10}$ for these positive ratios.

**Box arithmetic.** The computed $Q$ has absolute row sums below 4 by direct checks. The Euclidean weights $r_i$ are between .01 and .71. Enclosures throughout lie in $[0,.16]$. Hence the two products forming each input of (4), including formation of centers, radii and weights, are accurate in absolute value to $3\cdot10^{-12}$ each: dot length 2496, weighted absolute sum below .46. We shift the two inputs outward by $10^{-10}$ **before** inversion. At nonnegative input, $c^2-3Ab n^2\ge (1-2b)^2 n^2$ and the ratio of $c^2$ to the discriminant is below 8. Thus the computed root has relative error below $10^{-13}$, including rounding of constants. For a squared root up to 2 this gives absolute output error below $10^{-11}$ in $H$; larger outputs clip safely at the box boundary. The code shifts the two outputs outward again by $10^{-10}$. Repeated intersection is therefore rigorous without an accumulated iteration error.

For (6), use the same absolute dot error bound. Each $m_0,m$ lies between .002 and .5. The expression (5) is at most 625 with error below $10^{-10}$: its numerator is at least $(3A-b)m_0/2$ and is evaluated from roots with relative errors below $10^{-14}$. In the coefficients of (6), $G$ has absolute error below $10^{-11}$ and the positive-part argument below $3\cdot10^{-11}$. Every multiplier $r_i d_i$ is below .06. For $B(p)$ the dot error contributes below $4\cdot10^{-13}$ per term, the other elementary operations below $10^{-13}$ per term. Thus even a bound of $10^{-11}$ per coordinate for the three terms combined suffices. Final summation with absolute sum below $10^4$ (already from the crude coefficient bounds) adds less than $10^{-8}$. We allow $10^{-7}$ on the final score including (2), proving the stated strict result.

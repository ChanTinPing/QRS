# North XV. Homogeneous comparison for the first box

Here we give the compression and maximizer argument of North XV at the parameters of [the three-face calculation](ONE-BOX-THREE-FACES.md). The conclusion is a bound on the objective over a larger box. The application to the low region uses the additional interpolation step there.

The proof uses the selected scalar intervals and inverse budget, the two moment discrepancies of [XI](INTEGER-ARM.md), [South XXVII (1),(2),(7)–(9)](NULL-SURROGATE.md), and the raw matrix and interval arithmetic of [IX](INTEGER-MATRIX.md). The auxiliary inequalities of [South XXVIII §§1–3](MIDDLE.md) are recalled below. No IEEE calculations and no previous successful sign-test outputs are inputs to this check. The effective parameter range and dependencies on the scalar orbit theorem are unchanged.

## 1. A compression without additive loss

In XXVII (1) use the upper tangent prices $\eta=6.40018a$ and $b$ rounded upwards as in IX at $k=-.73$, with $.83<\eta<.85,\ 1/3<b<.4$. Write $c_i=EX^i$, $n=c_{s+t}$, $m=EP^sX^t$, $y=m^2-n^2\ge0$, $A=2/3-b$, $W_i=s(s-1)$ at $i=(s,t)$. Put
$$
 L(y;n)=(Am+(A-1/3)n)(m-n)^2,\qquad
 q(n,m)=\frac{Am+(A-1/3)n}{\eta(m+n)^2},\qquad m=\sqrt{n^2+y}.
$$
Then $L=\eta q y^2$. For $n\le N$, $n\le m\le U$ and $N\le U$,
$$
             q(n,m)\ge\min\{q(N,N),q(N,U)\}.                        \tag{2}
$$
Indeed it is decreasing in $n$ at fixed $m\ge n$, has no interior minimum in $m$, and $q(m,m)$ decreases in $m$. Also at fixed $y$, $\partial_n L=(m-n)^2[(b-1)+bn/m]\le0$.

Write $I=\{2,\ldots,97\}\times\{0,\ldots,25\}$, $J_s=\{s\ge98,t<26\}$, $J_t=\{s\ge2,t\ge26\}$. Replace the true response by the 62-arm one. Prior to multiplication by $\eta$ the following are the charges:

* On the true full input, [The direct two-arm estimate](DISK.md) gives $.000136\|Y\|^2$. We do **not** apply this to a coordinate projection, which need not belong to the cone.
* On the negative branch use XXVII (8) and the power bounds of IX. Dropping entries outside the rectangle costs at most
$$
 2\|Y\|(.008634\|Y_{J_s}\|+.039045\|Y_{J_t}\|)
 \ \le\ .17\|Y_{J_s}\|^2+1.70\|Y_{J_t}\|^2
    +\left(\frac{.008634^2}{.17}+\frac{.039045^2}{1.70}\right)\|Y\|^2 .
$$
  This uses $Y+Y_I$ against the image of the omitted vector under the self-adjoint negative branch. The integer call **tail** checks even slightly stronger bounds; its extra tests from IX are not needed here.
* For the positive branch use XXVII (9). At all first indices use the same decreasing weight in $t$, starting with
$$
  10000,5054,2884,1873,1319,983,763,612,503,423,361
$$
  and equal to 350 from index 11 on. The cut on $I$ is the quotient of the omitted weighted row sum by its row weight. For rows outside $I$ take the **entire** positive row, reinstating the two discarded first indices 0 and 1. At fixed arms the full first-index sum is $1-V$ independently of $s$, as in [VII §2](../estimates/FINE-CUT.md); the normalized second index is stochastically increasing in $t$. Thus on $J_s$ test row $(98,t)$ and on $J_t$ row $(98,26)$, with no division across a changing denominator. For the payments (2) use the upper bounds on $c_{98+t},\min(.383,c_{t+1})$ in $J_s$ and on $c_{28},c_{27}$ in $J_t$. Before rounding allowances, the code checks that payments minus prices exceed $.18$ and $1.75$ respectively.

The raw integer matrix $J^0$ at scale $Z=2^{41}$ already includes the row mass $1/W_i$. IX §1 bounds its orthonormal error by $.00006$. The grouped matrix at scale $2^{42}$ has entry errors below $5\cdot10^{-11}$, so any price or cut errors here are below $.000011$ (216 terms with weight ratios at most $10000/350$). The integer grouped row absolute sums are checked below $2^{43}$; dotting with the weights above stays in range. In particular the common numerical and analytic charges satisfy
$$
 .000136+.00006+.000011+
       \frac{.008634^2}{.17}+\frac{.039045^2}{1.70}
                 <.0016-\frac1{25000\cdot .83}.
$$
The two tail margins also cover $.17+.0016$ and $1.70+.0016$.

Add to $J^0_{ii}$ the ceiling of $Z(\mathrm{cut}_i+.0016)/W_i$ and replace any negative entries of the resulting matrix by zero, obtaining the **entrywise nonnegative symmetric matrix** $J$. The last step is an upper bound since $y_i\ge0$. With $\bar n_i$ the upper moment endpoints, we have proved
$$
 \frac{\Phi}{2\lambda}+\frac{\|Y\|^2}{25000}\ \le\
  B(y_I),\qquad
  B(z)=\frac{\eta}Z z^\top Jz-\sum_{i\in I}L(z_i;\bar n_i)/W_i.       \tag{3}
$$

## 2. One box, one terminal Schur comparison

Use the **upper** corner $u$ of the ordinary raw box of IX at $M\le.383$: $m\le\min(c_{t+1},.383)$, replacing $.383$ at $s>2$ by $.383-(\underline c_1-.383)^2/(1-\underline c_1)$ by Cauchy–Schwarz on $P\sqrt{1-P}$ and $\sqrt{1-P}$. Square and subtract the lower $n^2$ as in IX. The lower corner is zero on every coordinate. For the homogeneous test alone reduce the **upper** endpoint of the first coordinate to the lower endpoint returned at $.372$. Maximize $B$ over this full box, no calibration constraints remaining.

At a maximizer each coordinate has its gradient zero in the interior, nonnegative at its upper end and nonpositive at zero. Since
$$
  L'(z;n)=\frac{(m-n)((2-3b)m-bn)}{2m},
           \qquad m=\sqrt{n^2+z},
$$
is increasing, and $J\ge0$ entrywise, we can replace $u_i$ **simultaneously on all coordinates** by
$$
 \min\left(u_i,\left[\frac{C_i+\sqrt{C_i^2-b(2-3b)\bar n_i^2}}
                                      {2-3b}\right]^2-\bar n_i^2\right),
 \qquad C_i=(1-b)\bar n_i+2\eta W_i (Ju/Z)_i .                     \tag{4}
$$
Every maximizer survives each such update, regardless of whether the upper corners converge. The integer checker applies 80 rounds with the same upward version of IX's shifts ($24,57$), integer square roots and positive argument bounds.

For the resulting box let $p_i$ be the lower bound (2) with $N=\bar n_i$, $U$ an upper square root of $\bar n_i^2+u_i$, rounded **down** in units of $2^{-36}$ after evaluating the minimum. In this use $n$ is already $\bar n_i$. The final test on a generated strictly positive integer vector $x$ is
$$
        \max_i\frac{W_i(Jx)_i}{Z p_i x_i}<.997 .                     \tag{5}
$$
Only this exact test and positivity of $x$ matter, not the method of proposing it. All raw matrix products use IX's signed-integer routine with absolute row sums below $Z$ and vector entries below $2^{22}$. The remaining arithmetic is on unbounded integers and rationals.

By $2z_i z_j\le z_i^2x_j/x_i+z_j^2x_i/x_j$ and symmetry, every maximizer therefore has $B(z)\le-.003\eta\sum p_i z_i^2/W_i\le0$. This does **not** require that every channel lie in the final small box: it suffices that every maximizer of the enlarged problem lies there. This proves the required bound for the restricted box. The remaining slice is covered in [the face argument](ONE-BOX-THREE-FACES.md).

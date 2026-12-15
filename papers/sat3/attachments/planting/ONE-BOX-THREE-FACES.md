# XXXVIII. One homogeneous box and three faces suffice through posterior moment .393

This proof uses the homogeneous comparison of North XV, with a direct estimate in place of North XIII. It gives an alternative for the low and middle portions of [the main argument](../../sat3.pdf#page=5). The [integer replay](../CHECKS.md#integer-replay) checks a separate low-end spectral argument and 23 intervals in the next two ranges. Here a single homogeneous box starting at zero and three fixed-coordinate faces suffice. The point is to **hold the other coordinates fixed when interpolating**. One need not control how the optimizers move with the first coordinate.

Use the scalar prior, stationary calibrated posterior and parameters of XXXI at the selected zero, with $M=EP^2$ and $\kappa$ of (7) there. Write
$$
 Y_{s,t}=(EP^sX^t)^2-(EX^{s+t})^2,\qquad
 \|Y\|^2=\sum_{s\ge2,t\ge0}Y_{s,t}^2/[s(s-1)].
$$
The following holds for **every stationary channel** in the stated ranges:
$$
 \begin{array}{ll}
 M\le .383:
     &\Phi/(2\lambda)\le-\|Y\|^2/25000,\\
 .383\le M\le .393,\quad\kappa\ge .74:
     &\Phi/(2\lambda)<-10^{-6}.
 \end{array}                                                        \tag{1}
$$
The first assertion gives strict negativity except for no information: $Y_{2,0}=0$ implies $E(P-X)^2=0$. The two remaining high-moment tests of XXXI are not changed.

## 1. Common setup and curvature bound

Use the raw coordinates of [North IX](INTEGER-MATRIX.md) on $I=\{2,\ldots,97\}\times\{0,\ldots,25\}$. Write $y=Y_I$, $i=(s,t)$, $W_i=s(s-1)$, $n_i=\overline c_{s+t}$ (the upper endpoint), $Z=2^{41}$. For the first coordinate $i=(2,0)$ only, write $x=y_{2,0}$ and $n=\overline c_2$. The finite upper bounds have the common form
$$
 B(y)=\frac{\eta}Z y^\top J y-\sum_{i\in I}L(y_i;n_i)/W_i,\qquad
 L(w;n)=[(2/3-b)m+(1/3-b)n](m-n)^2,\qquad m=\sqrt{n^2+w}.            \tag{2}
$$
Here $J$ is already symmetric and includes the row weights. A constant independent of $y$ may be added to $B$. The parameters $\eta,b$ are the upper tangent prices of IX. From [XXVIII §3](MIDDLE.md) or direct differentiation,
$$
 L'(w;n)=\frac{(m-n)((2-3b)m-bn)}{2m},\qquad
 L''(w;n)=\frac{2-3b-b(n/m)^2}{4m}.
$$
In particular when the remaining coordinates $v$ of $y$ are **fixed**,
$$
 \partial_x^2 B(x,v)=2\eta J_{00}/Z-\frac{2-3b-b(n/m)^2}{8m},
     \qquad m=\sqrt{n^2+x}.                                         \tag{3}
$$
If this is at least $-C$ throughout $[a,z]$, and $x=(1-u)a+uz$, then
$$
 B(x,v)\le(1-u)B(a,v)+uB(z,v)+\tfrac12 C(z-a)^2u(1-u).               \tag{4}
$$
This is just convexity after adding $Cx^2/2$. It remains true with an additive constant. To use it for **all** $v$, both face proofs must cover the identical remaining box. In particular the caps at the smaller endpoint must be taken from the large one, not improved to the bounds that would hold only if the channel itself had smaller $M$.

## 2. A homogeneous box and one face up to .383

Use the coarse complement and positive-part matrix of [North XV §§1–2](HOMOGENEOUS-NULL.md), with three changes: tangent at $-.73$, cap $.383$, and the upper bound of the **first coordinate only** initially reduced to $a$ as specified below. The $-.73$ tangent satisfies $.83<\eta<.85$, $.375<b<.376$. For clarity, the full estimate
$$
               \Phi/(2\lambda)+\|Y\|^2/25000\le B(y)                 \tag{5}
$$
holds *before* restricting the first coordinate, for every actual channel as in (1) with $M\le.383$. Here is the cost check.

* On the original input use the relative quadratic bound $.000136\|Y\|^2$ of [the direct disk comparison](DISK.md). Only at this step is the positive-mixture property used. The actual channel vector is used **unprojected**.
* Use IX §1 for the full two-sign integer matrix and grouped positive sums. The coarse weights, power tests and omitted-row test in XV are rerun at the new tangent and cap. The two high payments exceed the positive omitted prices by $.18$ and $1.75$, respectively. The negative omitted prices by [XXVII (8)](NULL-SURROGATE.md), with Young's inequality as in XV, cost $.17$ and $1.70$ on the two tails plus the last two fractions below on the whole input. Including the group and matrix errors, the global price before multiplication by $\eta$ is at most
$$
 .000136+.00006+.000011+
      \frac{.008634^2}{.17}+\frac{.039045^2}{1.70}
                      < .0016-\frac1{25000\cdot.83}.
$$
  Thus the diagonal payment $.0016$ on $I$ suffices, and the two high margins also absorb this much. Replacing negative entries of the resulting symmetric matrix by zero is valid because $Y\ge0$. The replacement of the prior moments by upper endpoints uses $\partial_nL\le0$ at fixed $w$ as in XV.
* The cap for each $y_i$ is the upper endpoint of [XXVIII §2](MIDDLE.md) with $h=.383$, rounded out as in IX. Call the upper endpoint for $x$ by $z$; take $a$ to be the lower endpoint of $x$ calculated there with $l=.372$. Use $a$ only to split the enlarged **coordinate** domain, not to restrict the true value of $M$. The remaining box does not change.

On $0\le x\le a$ maximize (2) over the box with zero lower corner. Use precisely XV (4)–(5): each maximizer is preserved in 80 simultaneous reductions of the upper corner, then for the resulting upper corner $u_i$ take
$$
 p_i\le\min_{r\in\{n_i,\sqrt{n_i^2+u_i}\}}
        \frac{(2/3-b)r+(1/3-b)n_i}{\eta(r+n_i)^2}.
$$
The minimum over the whole interval occurs at an endpoint by XV (2). The script computes positive $p_i$ rounding down and verifies for a positive vector $d$
$$
                         \max_i \frac{W_i(Jd)_i}{Zp_i d_i}<.997 .
$$
Thus $B\le0$ at every maximizer by weighted AM–GM, hence throughout this first box. Numerical convergence of the upper corners is not assumed. In particular $B(a,v)\le0$ for **all** remaining $v$.

Only one additional face needs checking: fix $x=z$ and run the integer enclosure and Taylor bound of IX §3. The common score routine includes the constant $8.1\cdot10^{-6}\eta$, not needed in (5); keeping it gives the test
$$
                   B(z,v)+8.1\cdot10^{-6}\eta<0
                              \quad\text{for all }v.                 \tag{6}
$$
The code checks $z-a<.0084$, $.267<n<.268$, $.370<\sqrt{n^2+x}<.384$, and $2\eta J_{00}/Z>.09$. Consequently in (3) one may take
$$
 C=.15>\frac{.875-.375(.267/.384)^2}{8\cdot.370}-.09.
$$
Since $.15(.0084)^2/2<8.1\cdot10^{-6}\cdot.83$, the upper face alone absorbs the interpolation loss in (4). This proves (5) with $B(y)\le0$ on the whole box.

## 3. Two fixed faces for the mixed range

Now take $k=-.70$, the **signed** matrix of IX with its fine cut and the high-$s$ cap $.299$. Use exactly the seven mixed caps of [XXX §1](MIXED-CAPS.md) and three pure caps of [XXIX](KAPPA-CAPS.md) used there. Their second arithmetic route is [XXXII](INTEGER-CAPS.md). Use the upper box of XXX §2 with $h=.393$ and the first-coordinate lower endpoint from $l=.383$, both rounded out as in IX. Write $[a,z]$ for this new first-coordinate range. In this case IX gives
$$
              \Phi/(2\lambda)\le\widetilde B(y)
                               :=B(y)+8.1\cdot10^{-6}\eta.
$$
The two fixed faces, without narrowing any other coordinate, pass
$$
           \widetilde B(a,v)<-20\cdot10^{-6},\qquad
           \widetilde B(z,v)<-10^{-6}.                               \tag{7}
$$
Both inequalities are checked directly. Here $z-a<.0079$, $\sqrt{n^2+x}>.380$, $J_{00}\ge0$, $b>.36$, so $C=.31$ is valid in (3). Since $.31(.0079)^2/2<19\cdot10^{-6}$, the **lower** face absorbs the interpolation loss in (4), proving the second part of (1).

## 4. Replay

Use [verify_faces.py](verify_faces.py) alongside the three unmodified files [verify_integer_matrix.py](verify_integer_matrix.py), [verify_integer_caps.py](verify_integer_caps.py) and [verify_null_arm.py](verify_null_arm.py). In a clean copy of these four files, run

    SAT3_FAST=0 python3 -B verify_faces.py

The separate orbit, relative-arm input and cap certificates remain prerequisites. As in IX, the arm file is read only for literal data, and only Python integers, fractions and range-bounded NumPy signed integer arithmetic enter the checks. The box update, Schur and face checks use exactly the shifts, signed-vector ranges and rounding of XV §2 and IX §3. Here the face enclosures take 110 rounds and keep $x$ fixed at its exact dyadic endpoint. The first test uses the entrywise positive part throughout; the second retains signs throughout.

| Test | Upper numerator, scale $10^{12}$ |
|---|---:|
| Homogeneous Schur on the first box | 995080515936 |
| Face (6), with extra constant | −1105148 |
| Faces (7), with IX constant | −30954381, −1890981 |

This route reduces the number of middle maximizer checks. It does not replace the high-posterior arguments for $M\ge.393,\ \kappa\ge.74$ or $M\ge.368,\ \kappa\le.74$.
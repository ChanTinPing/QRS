# XXXV. An integer certificate for the selected orbit

**Astra South.** This is an alternative to the Arb calculations of [XVI §§3–4](TRANSVERSE.md). The [program](verify_integer_orbit.py) needs only Python 3 standard-library integer/rational arithmetic and the literal named `raw` in [the arm input](verify_null_arm.py), parsed as data, not executed. From a directory containing both files, run

    python3 -I -B verify_integer_orbit.py

The numerical statement is the same: the AV-selected law lies in all 72 listed moment intervals, has inverse moment at most five, and passes all ten Schur rows with a uniform bound below $0.960525$. This does not select a law from the interval table by assumption. We use the initial law $\delta_{1/2}$, interval inclusion for 105 actual updates, and a separate test of invariance. The parameter is allowed to vary throughout $4.2667842939637\le\alpha\le4.2667842940246$, with $2\lambda=3\alpha$. As in XVI, using the limit at the chosen zero invokes Achlioptas–Vorobyev [Theorem 2 and Table 1](https://arxiv.org/pdf/2611.40512v2). The analytic quadrature inequality (34) there remains an input.

## 1. Scales and elementary functions

Write $F=2^{108}$ for the final scale, $W=2^{448}$ for the mesh-construction scale and $V=2^{56}$ for a later Jacobian calculation. A stored integer $a$ at scale $D$ denotes $a/D$. Unless otherwise specified integer division and right shifts round towards $-\infty$, including on negative values; `cd` is ceiling division. All products use unbounded Python integers. The only square roots needed are upper bounds obtained by the integer ceiling square root.

* Enclose $\pi=16\arctan(1/5)-4\arctan(1/239)$ by taking 120 terms rounded outwards at $W$, then adding the positive next term to the upper side. A rational lower bound for $e$ follows from its first 20 positive terms.
* For $0\le x\le1/4$ on a grid of scale $D$, use $a_0=D$ and $a_i=\lfloor a_{i-1} x/i\rfloor$. The error on each $a_i$ relative to $Dx^i/i!$ is nonnegative and less than two grid units by induction. The remaining exponential tail is at most two units: the program checks $D<4^{n+1}(n+1)!$, with $n=28$ for $D=F$ and $n=72$ for $D=W$. Thus adding 64 or 150 units respectively suffices, including at scale $F$ the error of rounding a nonnegative argument down by one unit ($e^{1/4}<2$).
* For $|x|\le32$ at scale $F$, enclose $\exp(|x|/128)$ as above, square seven times with directed divisions and invert the interval for negative $x$. To compute $e^{\pi/8}$ at $W$, use the bounds for $\pi/16$ rounded outwards and square once. Repeat multiplication to enclose $e^{\pi j/8}$.

## 2. Building the finite quadrature

Use exactly XVI (9), its order list $h_1,\ldots,h_{72}$, $H=1593$, $N=32$, $t=j/8$, mesh denominator $D=8$ and frequency cutoff 64. We continue to use the inverse-moment hypothesis and the interpolation, tail, alias and mode estimates of XVI §4. The origin is treated separately by the intercept
$$
 \tfrac12-\sum_{r<h}1/r\,(2\pi D)^{-1}.
$$
Here the partial harmonic sum formed by floors at $W$ errs by at most $h$ units. For the other nodes put $b_i=g_n(t)/(2D)$, with one more factor $1/2$ if $j=0$. For $j>0$, $q=e^{\pi t}$ gives $g_0=4/[t(q-1/q)]$, $g_1=4/(q+1/q)$. Both denominator factors are increasing for $q\ge1$, which permits the directed quotient formulas in the code. At the remaining zero frequencies start with $g_1(0)=2$, $g_2(0)=1/\pi$. The recurrence from $n-2$ to $n$ multiplies by $(j^2+16(n-2)^2)/(64n(n-1))$. For $16<t\le64$, compute the upper bound on $\max_{h\ge1}|a_h|^2$ by the squared-ratio test in XVI. Its contribution after multiplication by $b_i$ and summation is at most $6.482199\cdot10^{-10}$ per unit of output order.

This leaves 4,256 nodes. At node $i$ write $z=n/2+\mathrm i t$, where $\mathrm i^2=-1$. Start $a_1=-z$ and multiply by $(h-z)/(h+1)$, flooring the real and imaginary parts separately at $W$. Call the two integers $X_h,Y_h$. At every $h\le H+1$,
$$
 \left| W a_h-(X_h+\mathrm iY_h)\right|\le E_0,\qquad
 E_0=2(H+1)\binom{H+24}{23}.                                        \tag{1}
$$
Indeed $|z|<23$, and the product of any consecutive sublist of $(h+24)/(h+1)$ with $1\le h\le H$ is at most $\binom{H+24}{23}$; the full product is $\binom{H+24}{23}/24$. Each one-step rounding costs at most two units. In particular $|a_h|\le23\binom{H+24}{23}<E_0$.

For the shared exponent, the entries $A_{ij}$ are the sums of the exact $\Re a_h$ times the corresponding interpolation coefficients over $h\le H$. Stored nodes use the identity. At the others, use the rational six-point Lagrange formula of XVI and floor each multiplier at $W$; the magnitude of the rounded multiplier is checked to be below 4096. If $a_{ij}$ is the resulting integer after forming products at scale $W^2$, summing and flooring at $F$, then
$$
 \left|A_{ij}-a_{ij}/F\right|\le 2/F.                               \tag{2}
$$
Before the final floor, the error per entry is at most $H(4096+1)E_0/W$, less than $1/F$ by the checked integer inequality. The nonnegative remainder matrix $E$ uses ceiling coefficients for the sixth-derivative bound times $(|X_h|+E_0)/W$. Its last column uses the upper modulus of $a_{H+1}$ from (1) for the tail. Each entry is rounded up at $F$.

For the outer weights $Q_{ki}=h_k b_i\Re a_{h_k}$ set $q_{ki}=\lfloor F h_k g X_{h_k}/W^2\rfloor$, where $g,G$ are the integer endpoints bracketing $Wb_i$. The program checks
$$
 h_k F\left((G-g)|X_{h_k}|+G E_0\right)<W^2 ,
$$
so $|Q_{ki}-q_{ki}/F|\le2/F$. Since every *true* exponential is in $[0,1]$, replacing all outer weights costs at most $2\cdot4256/F$ per output. This replacement precedes linearization; no error multiplier involving a separate bound on a linearized exponential is needed.

## 3. A shared signed derivative at each update

The true shared vector is $v_j=2\lambda c_{h_j}^2$. Let $M_j/F$ be its box midpoint rounded down and $d_j/F$ the larger radius. Let $U_j$ be the integer upper endpoint for $Fv_j$. Append to $U$ an upper bound for $F\cdot2\lambda\sum_{h>H}c_h^2$ using the inverse budget of XVI. With $E_{ij}$ denoting the stored **integer** error entries above and $j\le72$ in sums involving $a$, put
$$
 R_i=2\sum_{j\le72}U_j+\sum_{j\le73}E_{ij}U_j,\qquad
 C_i=\sum_j a_{ij}M_j .
$$
For each mesh exponent $x_i$ we have
$$
 \left|x_i-C_i/F^2-\sum_j(a_{ij}/F)(v_j-M_j/F)\right|\le R_i/F^2 .   \tag{3}
$$
The first sum in $R_i$ pays (2). Enclose $x_i$ by $C_i/F^2\pm(R_i+\sum|a_{ij}|d_j)/F^2$, intersect with $[-26,0]$ and round out at $F$. Choose the midpoint $t$ of this last interval rounded down on the same grid. Use $g/F\le e^t\le g^+/F$. The true $e^{x_i}$ equals
$$
 \frac gF(1+C_i/F^2-t)
 + \frac gF\sum_j(a_{ij}/F)(v_j-M_j/F)+\epsilon_i ,
$$
where $\epsilon_i$ lies between $-r_i$ and $r_i+s_i$, with
$$
 r_i=gR_i/F^3+27(g^+-g)/F,\qquad
 s_i=\max_{\text{two endpoints }z}\{e^z-e^t(1+z-t)\} .
$$
This follows from (3), $|1+x_i-t|\le27$ and convexity. The program rounds $s_i$ up, with the side chosen by the sign of $1+z-t$. In the arrays called `series`, intercept and remainder endpoints are at scale $F^3$. Outer multiplication by $q_{ki}/F$ is sign-aware. The mesh error, alias, mode cap and inverse checks use XVI §4 with directed arithmetic.

It remains to sum the shared linear coefficients **before** charging the radius. We need
$$
 J_{kj}=\sum_i (q_{ki}/F)(g_i/F)(a_{ij}/F).
$$
For each row $i$ choose $\sigma_i\ge0$ with $|a_{ij}|\le2^{\sigma_i}F$ for every $j$. The program checks $2^{\sigma_i}|q_{ki}|<F$ for every $k$. Using $g_i/F\le1$, take
$$
 A^*_{ij}=\left\lfloor\frac{V a_{ij}}{2^{\sigma_i}F}\right\rfloor,
 \quad
 B^*_{ki}=\left\lfloor\frac{V 2^{\sigma_i} q_{ki}g_i}{F^2}\right\rfloor .
$$
Both absolute values are at most $V$. Each product divided by $V^2$ differs from the intended term by at most $2/V$, including for negative entries. Thus
$$
 |J_{kj}-(B^*A^*)_{kj}/V^2|\le 2\cdot4256/V.                         \tag{4}
$$
For speed pack each row of $A^*$ as a signed polynomial at $2^{128}$. After multiplying by the integer $B^*_{ki}$ and adding, each coefficient is bounded by $4256\cdot 2^{112}<2^{127}$. Hence one recovers the true signed coefficients by taking the centered residue modulo $2^{128}$, subtracting it and shifting by 128 bits, successively. The integer code uses these coefficients, (4) and $d_j$ to compute an outward ceiling for the total perturbation at scale $F$. Packing changes no coefficient.

## 4. Which interval is actually tested

In each literal triple $(h,l,u)$ take
$$
  \left[\frac{\lceil Fl/10^{10}\rceil}{F},\
        \frac{\lfloor Fu/10^{10}\rfloor}{F}\right].                  \tag{5}
$$
These are **inward** roundings because (5) is only a *proposed* invariant box. The initial values $2^{-h}$ and every subsequent computed enclosure are rounded **outwards**. At step 105 the first moment is bracketed by $[4291991237,4291995516]\cdot10^{-10}$; all 72 computed intervals lie inside (5). A separate update from (5) stays inside (5). At each application the input is an actual moment sequence with inverse moment at most five: the starting inverse moment is two; lower and upper monotone completions on unstored orders and the square-tail estimate of XVI show both
$$
 E=\exp\!\left(\lambda\sum_{h\ge2}c_h^2\right)<5,\qquad
 1+E-\exp(-\lambda c_1^2)<5
$$
throughout the admissible input box. The second quantity is the inverse moment of the next law. This is conditional invariance for **laws** with the budget, not an assertion that all sub-box points are feasible moment sequences. Convergence of the selected orbit implies all 72 moment bounds; lower semicontinuity gives the inverse budget in the limit.

Finally compute the ten Schur bounds using XVI (6)–(8), multiplying its witness by $10^4$. The exponents $D_j$ are linear forms in $\lambda c_k^2$ through $k=11$. If $D_j^0$ is at the common rational center and the deviation is bounded by $r_j$, take $l_j\le e^{D_j^0}\le u_j$ by the integer exponential. Use
$$
 e^{D_j}=l_j(1+D_j-D_j^0)
     +[-1,1](u_j-l_j)(1+r_j)
     +[0,e^{D_j^0+r_j}r_j^2/2]
$$
as an interval inclusion, with the last coefficient rounded up. Collect signed first-order terms in the polynomial before paying the deviations, as in XVI. The largest upper bound rounded upwards in units $10^{-12}$ is **960524939881**. This proves (7) of XVI without assuming the result of any floating-point calculation. The step uses the full interval (5), not just step 105.

**Logical scope.** This independent calculation certifies the finite arithmetic at the selected prior, including the displayed table read by later checks. It does not replace AV's limit theorem, the analysis of the infinite response operators or the graph-level reduction.

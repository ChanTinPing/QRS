# At the uninformative cut, all posterior thresholds reduce to a scalar derivative-square test

**Abstraction III.** This continues [Positive Spine](POSITIVE-SPINE.md) (PS). We are at the stationary cut $P=X$, not at a general stationary cut. The formulas below are exact. They give sufficient tests for contraction of the *linearized channel*; no numerical certificate or optimality of the cut is asserted.

## 1. Shared random fractional maps

For a sample of the scalar environment in PS, write
$$
 g_+(x)=\frac{U+xbC}{1-xbV},\qquad g_-(x)=\frac{(1-xb)V}{1-xbV},
 \qquad S f(x)=2\lambda E\sum_{\sigma=\pm}|g_\sigma'(x)|^2 f(g_\sigma(x)).
$$
Here $U,V$ are the two old oriented probabilities, $C=1-U-V$, and $b$ is the new sibling prior. At the null cut $u=U,v=V,B=b$ in PS. With $\mathcal K$ as in PS (5), for every finite $d$,
$$
 \boxed{\quad
  \mathcal K^d{\bf1}(x,r)
       \le [S^d{\bf1}(x)]^{1/4}[S^d{\bf1}(r)]^{3/4},\qquad
  \mathcal K^d{\bf1}(x,x)=S^d{\bf1}(x).\quad}                     \tag{1}
$$
Indeed the two arguments follow *the same maps*, and each weight, apart from the common mark intensity, is
$|g_\sigma'(x)|^{1/2}|g_\sigma'(r)|^{3/2}$. Multiply along the path, then apply Hölder to the one common sequence of environments and signs. The equality on the diagonal also follows directly. Nonnegative integrals may be extended valued.

The function $S^d{\bf1}$ is convex: for each path the composed map is fractional linear with denominator positive on $[0,1]$, and its squared derivative is a constant divided by the fourth power of that denominator. Constant maps contribute zero. Consequently, if at some finite $d$ both
$$
            S^d{\bf1}(0),\quad S^d{\bf1}(1) \le q^d,\qquad q<1,   \tag{2}
$$
then every $d$-step mass contracts by $q^d$. The test uses **two input points**, not all pairs of priors and thresholds. The endpoint $1$ can be used as a continuous extension of each individual path even though it may not be an admissible prior. A divergent integral there simply makes this test inconclusive. More generally a bounded positive function $f$ bounded away from zero with $Sf\le qf$ suffices by the same Hölder argument applied to $f(x)^{1/4}f(r)^{3/4}$.

## 2. Why this also controls the moment norm

Under (2) or the stated bounded-weight test,
$$
                         \|h_1\|_m\le q\|h_0\|_m                    \tag{3}
$$
for every admissible initial perturbation of the null cut, in PS notation. The argument is worth giving because small total mass need not directly control the norm in PS (4).

First take the alternate channel $\beta$ to equal the null channel whenever the prior exceeds $1-\delta$, for some fixed $\delta>0$. Its call difference $H$ from the null cut is nonnegative by Jensen, supported at $x\le1-\delta$, and bounded above by $\pi(dx)(1-r)dr$. The metric kernel in PS (4) at the null cut, integrated over this first argument, is a **bounded** function of the second argument: indeed
$$
 \int_0^1\frac{2(1-r)}{(1-rZ)^3}\,dr=\frac1{1-Z},\qquad
                      E_\pi(1-Z)^{-1}<\infty .
$$
The other denominator $1-xyZ$ is at least $\delta$. Thus $[h_0,h_{2j}]_m\le C_\delta\|H\mathcal K^{2j}\|_{\rm mass}$. By self-adjointness at a stationary cut (PS §1), the left hand side is $\|h_j\|_m^2$. Under (2) this gives $\|h_j\|_m\le C'_\delta q^j$ at multiples of $d$, and similarly at all $j$ for the weight test. Also $\|h_j\|_m^2=[h_{j-1},h_{j+1}]_m\le\|h_{j-1}\|_m\|h_{j+1}\|_m$. Hence the successive nonzero norm ratios cannot decrease. If a norm vanishes, the first norm after time zero must already vanish, or the same argument gives a contradiction. This proves (3) for the truncated initial change.

Let $\delta\downarrow0$. Both the truncated moment direction and its first update converge in the norm by the finite marked-tree bounds of PS §1 and dominated convergence. This proves (3) without truncation. It also gives a strict negative second variation along each nonzero straight-direction perturbation. These are statements about the quadratic term, not global optimality or even a uniform nonlinear basin.

## 3. A positive series interface

Write $A$ and $D$ for the independent no-hit products of the two old lists, so $U=(1-A)D/(A+D-AD)$ and $V=(1-D)A/(A+D-AD)$. Set $L=A^{-1}-1,R=D^{-1}-1$. For $f_z(x)=(1-zx)^{-4}$, $0\le z<1$, direct substitution gives
$$
 S f_z(x)=2\lambda E_b\, b^2 \{K_+(z,xb)+K_-(z,xb)\},
$$
where
$$
 \begin{split}
 K_+(z,t)&=E\frac{(1+L)^2(1+R)^2}{(1+L+R-zL-tR-zt)^4},\\
 K_-(z,t)&=E\frac{A^2R^2}{(1+AR(1-z)(1-t))^4}.
 \end{split}
$$
Put $a_n(w)=E[A^2(1-A(1-w))^n]$. Then
$$
 \begin{split}
 K_+(z,t)&=\sum_{n\ge0}\binom{n+3}{3}a_n(z)a_n(t),\\
 K_-(z,t)&=\sum_{n\ge0}\binom{n+3}{3}a_{n+2}(0)a_n(z+t-zt).        \tag{4}
 \end{split}
$$
For the first identity multiply numerator and denominator by $(AD)^4$ and expand using $1-(1-A(1-t))(1-D(1-z))$. For the second multiply by $D^4$ and use $1-(1-D)(1-A(1-z)(1-t))$. Tonelli applies termwise. Keeping the second argument $z+t-zt$ together preserves positivity on $[0,1]^2$; expansion in the two variables separately need not. For a nonnegative finite mixture of the $f_z$, $Sf$ is convex by the same fractional-map reasoning as in §1, or termwise from (4). Thus upper chords for $Sf$ and lower tangents for $q f$ give a finite mesh interface whenever the required one-point integrals can be rigorously bounded.

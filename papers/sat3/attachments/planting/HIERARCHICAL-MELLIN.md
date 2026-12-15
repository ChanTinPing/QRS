# A multiplicative Fourier–Gram calculus through every finite survey hierarchy

**South, internal proof draft.** The scalar-survey Fourier–Gram formulas in [Achlioptas–Vorobyev, Lemmas 7–8](https://arxiv.org/pdf/2611.40512v2) diagonalize the effect of adding independent warnings to the two lists at one site. We give a recursive spectral measure which allows the same analysis at **all** finite hierarchy depths, with arbitrary ordered positive inverse parameters. The terminal gaps can be real, not only hard. In particular the two-arm cost is convex in the intensity measure at full depth, the tilted update is a compression of a positive multiplication operator at the differential level, and a simultaneous update increases the score. This does not prove a one-level optimizer or a new threshold value.

Use [OB] (ONE-LITERAL-BUDGET.md, earlier work) §1 with $y_1>\cdots>y_l>0$. A type at height zero is $x\in[0,\infty]$; at every next height it is a probability law on the preceding space. Addition of types is the law of the sum of **independent** children, recursively. At height $j$ denote the transformed single cost by $b_j(u)$ and the transformed two-input minimum by $c_j(u,v)$. At the leaves these are $x$ and $\min(x,x')$. At height $j\ge1$, apply $-y_j^{-1}\log\mathbb E e^{-y_j C}$ over the children independently. Single cost adds. Write $b,c$ for the top functions, $f_u$ for the OB feature of a type, and $\xi$ for the query measure. We use
$$
 \int f_u\,d\xi=b(u),\qquad
               \langle f_u,f_v\rangle_\xi=c(u,v).                   \tag{1}
$$
The span of finite-single-cost features, closed in real $L^2(\xi)$, is denoted by $\mathcal H$. Only this subspace is needed.

## 1. An abstract closure rule with the mass retained

Suppose a type carries a number $0\le t_u\le1$ and complex characters $z_u(\omega)$ on a probability space $(\Omega,\mu)$. Both the number and the characters multiply under addition, and at the zero type they are all one. Assume
$$
 |z_u(\omega)|\le\sqrt{t_u},\qquad
     Z(u,v)=t_u+t_v-\int z_u\overline{z_v}\,d\mu,\qquad
     0\le\int z_u\overline{z_v}\,d\mu\le\sqrt{t_ut_v}.               \tag{2}
$$
The integral is real. For $0<\theta<1$ one can represent $Z^\theta$ in exactly the same form with $t^\theta$. The new space consists of
$(n,\eta,\omega_1,\ldots,\omega_n)$, $n\ge0,\eta\in\mathbb R$, with measure
$$
 \frac{\theta\,|\Gamma((n-\theta)/2+i\eta)|^2}
           {2\pi\Gamma(1-\theta)n!}\,d\eta\,d\mu^{\otimes n}.
                                                                    \tag{3}
$$
Use the character
$$
           t_u^{(\theta-n)/2+i\eta}\prod_{i=1}^n z_u(\omega_i),       \tag{4}
$$
set to zero when $t_u=0$. It multiplies and is bounded in absolute value by $t_u^{\theta/2}$.

Here is a derivation. Write $t=t_u,s=t_v,B=\int z_u\overline{z_v}\,d\mu$. For $ts>0$ expand
$$
 t^\theta+s^\theta-(t+s-B)^\theta
 = t^\theta+s^\theta-(t+s)^\theta
   +\sum_{n\ge1}\frac{\theta\Gamma(n-\theta)}
             {\Gamma(1-\theta)n!}\,B^n(t+s)^{\theta-n}.
$$
We have $0\le B/(t+s)\le1/2$. For the index zero use
$$
 t^\theta+s^\theta-(t+s)^\theta
 =\frac{\theta}{\Gamma(1-\theta)}
   \int_0^\infty(1-e^{-ta})(1-e^{-sa})\,a^{-1-\theta}\,da .
$$
Apply Parseval in $\log a$, with each factor carrying $a^{-\theta/2}$. The Fourier transform is $-\Gamma(-\theta/2-i\eta)t^{\theta/2+i\eta}$ by integration by parts. For $d=n-\theta>0$ the same computation with $a^{d/2}e^{-ta}$ on one side, $a^{d/2}e^{-sa}$ on the other gives
$$
 (t+s)^{-d}=\frac{1}{2\pi\Gamma(d)}
    \int_{\mathbb R}|\Gamma(d/2+i\eta)|^2
               t^{-d/2+i\eta}s^{-d/2-i\eta}\,d\eta.
$$
This proves the representation. Setting $t=s=B=1$ proves that (3) has mass one, so that the bounded characters justify all complex integrals. When $ts=0$, both the Gram term and the corresponding difference of powers vanish. The new Gram integral is nonnegative by the expansion and bounded by $\sqrt{t^\theta s^\theta}$ by (4).

Next, average over two independent child laws. Use the averaged $t^\theta$ and the averaged characters (4). The bound on each character persists by Cauchy–Schwarz and multiplication persists by independence. This is the closure rule. Its special feature, beyond positivity of the new Gram, is that its coordinates continue to **multiply** under the second operation, addition of independent inputs.

## 2. Initializing and closing the hierarchy

For real terminal gaps take $t_x=e^{-y_1 x}$ and $Z(x,x')=\max(t_x,t_{x'})$. The Gram term in (2) is $\min(t_x,t_{x'})$. Use
$$
             z_x(\omega)=t_x^{1/2+i\omega},\qquad
                 d\mu(\omega)=\frac{d\omega}{2\pi(1/4+\omega^2)}
$$
with zero character at zero mass. This follows by writing the minimum as $\sqrt{ts}\exp(-|\log t-\log s|/2)$ and integrating the Cauchy density. On hard leaves one can simply use the single character $t_x\in\{0,1\}$. Average at level one. At each subsequent step apply §1 with $\theta=y_j/y_{j-1}$, and then average. At the top we arrive at (2) with
$$
                        t_u=e^{-y_l b(u)},\qquad
                        Z(u,v)=e^{-y_l c(u,v)} .
$$
Infinite costs at some inner children are permitted. For the remainder take types with finite top $b$, so their top $t$ is positive.

Use the following final, generally infinite, measure and characters, with $n\ge0$ and the *current* $(\Omega,\mu)$:
$$
 \begin{aligned}
 d\sigma &=\frac{|\Gamma(n/2+i\eta)|^2}{\pi y_l n!}
                     \,d\eta\,d\mu^{\otimes n},\\
 M_u &=t_u^{-n/2+i\eta}\prod_{i=1}^n z_u(\omega_i),
                    \qquad D_u=1-\Re M_u .
 \end{aligned}                                                       \tag{5}
$$
Always $|M_u|\le1$, $M_{u+v}=M_uM_v$ and $0\le D_u\le2$. The logarithmic version of the preceding expansion is
$$
 c(u,v)=\frac{b(u)+b(v)}2-\frac{\log2}{y_l}
    +\frac12\int\big[\Re(M_u\overline{M_v})-\mathbf1_{n=0}\big]\,d\sigma .
                                                                    \tag{6}
$$
For $n\ge1$ use $-\log(1-B/(t+s))$ and the displayed Parseval formula with $d=n$. The total measure for these $n$ is $2\log(2)/y_l$. For $n=0$ use
$$
 \int_\mathbb R(\cos(\eta w)-1)\frac{|\Gamma(i\eta)|^2}{2\pi}\,d\eta
                 =-\log\cosh(w/2).
$$
Indeed two derivatives and the $d=2$ Parseval formula give $-1/(4\cosh^2(w/2))$; the values and first derivatives agree at zero. This zero mode is absolutely convergent in (6) because of the subtraction. Formula (6) accounts for $-\log(t+s)$ and all remaining powers, including both endpoints of the two-arm expansion.

## 3. Exact isometry and the two-arm cost

Take $v=0$ in (6) and then subtract the two one-input identities from (6). This gives
$$
 \int D_u\,d\sigma=b(u),\qquad
         2c(u,v)=\int\Re[(1-M_u)(1-\overline{M_v})]\,d\sigma .
$$
On the other hand the integral of $\Re[(1-M_u)(1-M_v)]$ is zero by multiplicativity and $b(u+v)=b(u)+b(v)$. These real parts are integrable: $|1-M_u|^2\le2D_u$. Averaging the two formulas proves
$$
            \int D_u D_v\,d\sigma=c(u,v).
$$
Thus (1) gives a fixed real isometry
$$
             \mathcal U:\mathcal H\to L^2(\sigma),\qquad
                           \mathcal U f_u=D_u .                      \tag{7}
$$
Its construction depends on the hierarchy parameters, not on any input distribution.

Let $\nu$ be a finite positive measure of warning types with $\int b\,d\nu<\infty$. Draw two independent Poisson lists of intensity $\nu$ and sum each list using the independent addition. Write $A(\nu)$ for the expected transformed minimum of the two sums. With $a=\int f_u\,d\nu(u)$ and $D=\mathcal U a=\int D_u\,d\nu(u)$ one has
$$
 \boxed{\quad A(\nu)=\tfrac12\int(e^{-2D}-1+2D)\,d\sigma,\qquad
                                   D\ge0.\quad}                     \tag{8}
$$
Indeed for one list sum $Y$, $\mathbb E M_Y=\exp(\int(M_u-1)d\nu)$. For the two lists the real product expectation in (6) is $e^{-2D}$. To justify the exchange directly use the expression with $(1-M)$ above and $\mathbb E\int |1-M_Y|^2d\sigma\le2\int b\,d\nu$. The feature integrals are legitimate $L^2$ integrals by (1) and $\int\sqrt b\,d\nu<\infty$; the character integrands $D_u$ are nonnegative. Finally $\int D\,d\sigma=\int b\,d\nu$. No stochastic independence between the two uses of one character in (7) is required.

Let $q$ be the feature of the tilted outgoing literal from this environment, defined by OB §3 (take the extra warning on one specified side). It belongs to $\mathcal H$ by OB (6) and the finite one-arm cost; the same computation applies for any warning intensity. Then
$$
                  2q=\mathcal U^*(1-e^{-2D}).                        \tag{9}
$$
Indeed, differentiate (8) upon adding a small intensity of a fixed type $u$. The derivative is $\int(1-e^{-2D})D_u\,d\sigma$; the factor multiplying $D_u$ is bounded and belongs to $L^2$. Poisson insertion on either side and the tilted increment identity give $2\langle q,f_u\rangle_\xi$. This insertion is dominated by the single cost of the added type. Now use the definition of the closed span in (7).

## 4. Convexity, contraction tests and score ascent

For two intensities use primes to denote the second point. Write $D_t=(1-t)D+tD'$ and use $M_\Phi$ for multiplication by a bounded scalar function $\Phi$. On $\mathcal H$ set
$$
 K_t=\mathcal U^*M_{\exp(-2D_t)}\mathcal U,\quad
                 e^{-4B}I\preceq K_t\preceq I,\qquad
 B=\max(\nu(\text{all}),\nu'(\text{all})) .
$$
The bounds use $0\le D_t\le2B$ and the isometry. Equations (8)–(9) imply
$$
 \begin{aligned}
 q'-q&=\int_0^1 K_t(a'-a)\,dt,\\
 R(\nu,\nu')&:=A(\nu')-A(\nu)-2\langle q,a'-a\rangle_\xi\\
 &=2\int_0^1 (1-t)\langle a'-a,K_t(a'-a)\rangle_\xi\,dt.
 \end{aligned}                                                       \tag{10}
$$
In particular
$$
 e^{-4B}\|a'-a\|^2\le R(\nu,\nu')\le\|a'-a\|^2,\qquad
                  \|q'-q\|^2\le\langle q'-q,a'-a\rangle_\xi .
$$
The second assertion follows by squaring the averaged positive contraction. All norms without a subscript are in $\mathcal H$. The cost is strictly convex in the **intensity feature**, not necessarily in a parametrization of that feature.

In 3-SAT at density $\alpha$ take $\lambda=3\alpha/2$. Form each warning by the minimum of two independent literals of law $P$ and take intensity $\lambda$ times its law, so $a=\lambda m^2$, $m=\int f_u\,dP(u)$ and $q=m(TP)$. Write $F(P)=A(\nu)-(4\lambda/3)\int m^3\,d\xi$. Assume finite single costs. For any other law $P'$ at the same parameters,
$$
 \begin{aligned}
 F(P')-F(P)&=\frac{2\lambda}{3}
            \int[\mathcal B(q,m)-\mathcal B(q,m')]\,d\xi
                                  +R(\nu,\nu'),\\
 \mathcal B(x,y)&=x^3-y^3-3y^2(x-y)=(x-y)^2(x+2y).
 \end{aligned}                                                       \tag{11}
$$
This follows by expanding (10). Taking $P'=TP$ proves simultaneous score ascent, strict unless $m=q$. In contrast with a first variation, (11) also counts the full finite change on tests with $m=0$. The output has finite single cost by the one-arm estimate. The same proof applies to $k$-ary warnings from $k-1$ independent literals with $a=\lambda m^{k-1}$, $\lambda=k\alpha/2$, correction $2\lambda(k-1)\int m^k/k$, factor $2\lambda/k$ in (11) and the Bregman difference of $x^k$ in place of the cubic.

As an example of the exact extra estimate required for a fixed-point uniqueness argument, suppose two 3-SAT input laws have $m,m'\le w$ pointwise, with $w$ bounded and positive. Interpret the isometry as zero on $\mathcal H^\perp$, and extend $K_t$ likewise. Suppose that at both endpoints
$$
                2\lambda\,M_{\sqrt w}K_t M_{\sqrt w}\preceq\gamma I,
                     \qquad t=0,1,\qquad \gamma<1.                  \tag{12}
$$
The same holds throughout by scalar convexity of the exponential. The first line of (10) then gives
$$
           \|\sqrt w(q'-q)\|_{L^2(\xi)}
                    \le\gamma\|\sqrt w(m'-m)\|_{L^2(\xi)},
$$
since $(a'-a)/\sqrt w=\lambda(m'+m)(m'-m)/\sqrt w$. If both are fixed points their features, hence their laws by [FP §4] (FIXED-POINTS.md, earlier work), coincide. This test alone does **not** prove (12). In particular, exact copies of a one-step law at different active levels must be accounted for before seeking a strict estimate on a common class.

**Scope.** The construction specifies the positive spectral measure at every step, including the fractional transitions. It does not assert uniform spectral gaps, a preferred active level, or that collapse of levels preserves the variational score. These are separate from the existence of an all-depth isometry.

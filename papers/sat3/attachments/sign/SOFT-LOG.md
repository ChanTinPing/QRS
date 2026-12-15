# A strictly convex observable for the purely soft branch

**3-SAT sign X.** The preceding [hard escape](HARD-ESCAPE.md) leaves only the stationary branch with $\Pr(P=1)=0$ for a positive maximum. Here we obtain an exact single-site expression for its score. The entire nonlocal output term is replaced by a **linear** log loss, leaving a strictly concave expression in moments. Even away from stationarity that log loss after one update is a strictly convex function of the input channel. At a nonnull soft fixed point the direction coming from no information must therefore expand in this observable. This is not yet an instability proof: expansion in one observable need not be expansion in the self-adjoint metric, or persist under iteration.

As in [WS §3](../derivative/WEAK-SPLIT.md) use scalar stationarity, $E(1-X)^{-1}<\infty$, and $\lambda=3\alpha/2$. We also use $\mu=EX<1/2$ (true here since $.42919<\mu<.4292$). Write $T$ for the posterior update and $N$ for the no-information channel $P=X$.

## 1. No unintegrable hidden tail at a soft fixed point

Suppose $\gamma=T\gamma$ and $\Pr(P=1)=0$. Then
$$
                 E(1-P)^{-r}<\infty \quad (r>0).                  \tag{1}
$$
Indeed put $Y=-\log(1-P)$ and use $A,B$ for the whole positive and negative posterior survival products, $a,b$ for the corresponding prior products, $W=A+B-AB$, $w=a+b-ab$. By WS $1-P_o=A/W$ and the tilt is $W/w\le1/b$. In particular $-\log(1-P_o)\le\sum_+\min(Y_i,Y_i')$. The factor $1/b$ is independent of this sum and has finite mean $C$ by Poisson multiplication and $1-X_1 X_2\ge1-X_1$.

For $M_L(r)=E e^{r\min(Y,L)}$ and any $K>0$, this gives
$$
 M_L(r)\le C\exp\{\lambda(E e^{r\min(Y,Y',L)}-1)\}
       \le C\exp\{\lambda(e^{rK}-1+\Pr(Y'>K) M_L(r))\}.
$$
The cap on the sum can be replaced by capping each summand. Choose $K$ sufficiently large, then $r_0>0$ sufficiently small, that for $0\le r\le r_0$ the last bound evaluated at $M_L(r)=2C$ is strictly less than $2C$. Since $M_L(0)=1$ and $M_L$ is continuous, it cannot reach $2C$ there. Let $L\to\infty$ and then double the available exponent repeatedly using $2\min(Y,Y')\le Y+Y'$. This proof does not give uniform constants over different soft fixed points.

## 2. The logarithmic balance at an arbitrary input

Let $\gamma$ now be any channel with finite $E[-\log(1-P)]$. Write
$$
 \mathcal L(\gamma)= E\log\frac{1-X}{1-P},\quad
 m=m_{s,t}=E[P^sX^t],\quad n=c_{s+t},\quad c_i=EX^i,\quad
 \int f=\sum_{s\ge2,t\ge0}\frac{f_{s,t}}{s(s-1)}.
$$
Then $\mathcal L$ is affine in the law, nonnegative by Jensen, and
$\mathcal L(\gamma)=\sum_{s\ge2}(m_{s,0}-c_s)/s$. Define
$$
 a_{s,t}=s(1-c_{t+1})-1>0,\qquad
 \mathcal C(m)=\lambda\int\left[a_{s,t}(m^2-n^2)+\frac43(m^3-n^3)\right].
$$
The symbol $a_{s,t}$ is distinct from the list survival $a$. The identity is
$$
       \boxed{\quad \mathcal L(T\gamma)=\Phi(\gamma)+\mathcal C(m).\quad}       \tag{2}
$$
In particular at a soft fixed point the test is exactly $\mathcal L(\gamma)-\mathcal C(m)\le0$. This difference is strictly concave on the convex set of finite-log channels, but that does not imply it is nonpositive on the generally nonconvex set of fixed points.

**Proof.** The log at the output is integrable by the one-generation bound of §1. On live states
$$
 \log(W/w)=\log(A/a)+\log[(1-P_o)^{-1}(1-X_o)].
$$
Take expectation with the WS tilt. For the first term on the right, mark a positive pair with prior $z=X_1X_2$ and report $Z=P_1P_2$. Relative to the old star its tilt multiplier is $(1-ZV')/(1-zV)$ where $V',V$ are the old negative-oriented posterior and prior. Crucially $E[V'\mid\text{old priors}]=V$ and $V\sim\pi$ by scalar stationarity; posterior stationarity is unnecessary. Therefore the **negative** of this term has expectation
$$
 \lambda E\frac{1-ZV}{1-zV}\log\frac{1-z}{1-Z}
 =\lambda\sum_{s\ge1,t\ge0}\frac{m_{s,t}^2-c_{s+t}^2
                  -c_{t+1}(m_{s+1,t}^2-c_{s+1+t}^2)}{s}
 =\lambda\int a_{s,t}(m^2-n^2).
$$
For the expansion, the prior log term uses average multiplier one; expand the two logs and the geometric denominator with the same multiplier. All separate power sums are integrable since $V$ is independent of the pair and $1/(1-zV)\le1/(1-V)$. Use $m_{1,t}=c_{1+t}$ and shift the second index in $s$.

The clause expectation of the log compatibility ratio under its own tilt is $\int(m^3-n^3)$ by the Taylor series of $(1-z)\log(1-z)$ and the geometric prior denominator. Subtract this with coefficient $2\alpha=4\lambda/3$ from the tilted vertex log as in WS; (2) follows.

## 3. Exact strict convexity and first-step expansion

Use another finite-log channel $\beta$ with moment array $m'=m+d$; let $q=m(T\gamma)$. Adding (2) to the exact Bregman identity WS (5) gives
$$
 \begin{split}
 \mathcal L(T\beta)-\mathcal L(T\gamma)
 &=2\lambda\int m(a_{s,t}+2q)d\\
 &\quad+\lambda\int(a_{s,t}+2q)d^2+R_{\gamma,\beta},\\
 0&\le R_{\gamma,\beta}\le \lambda^2\int((m')^2-m^2)^2 .             \tag{3}
 \end{split}
$$
In fact (3) is a convexity identity even in the **squared** moments, with the first two terms together equal to $\lambda\int(a_{s,t}+2q)((m')^2-m^2)$. The gap in the ordinary affine channel coordinate is strictly positive unless the laws agree, by $a_{s,t}>0$ and moment determination. All terms are integrable as above, or by $m,m'\ge n$ and finiteness of $\mathcal C$ at either channel. The linear term gives the derivative along the corresponding segment since the remaining terms are quadratic in its length.

For a nonnull soft fixed point $\gamma$, put $v=m-n$. Apply (3) first at $\gamma$ towards $N$, and then at $N$ towards $\gamma$. Along $\gamma_u=(1-u)N+u\gamma$, let $D_u$ denote the derivative of $\mathcal L(T\gamma_u)$ with respect to $u$. Then
$$
 \begin{aligned}
 D_1-\mathcal L(\gamma)
   &=\lambda\int (a_{s,t}+2m)v^2+R_{\gamma,N}>0,\\
 \mathcal L(\gamma)-D_0
   &=\lambda\int (a_{s,t}+2n)v^2+R_{N,\gamma}>0.                   \tag{4}
 \end{aligned}
$$
The same line satisfies $\mathcal L(T\gamma_u)<\mathcal L(\gamma_u)$ for every $0<u<1$. Thus the first step loses information along the entire open chord, in this precise observable. It does **not** follow that the image is on the chord or below it in conditional convex order. Extending an expansion test through further generations, or controlling the linear tail of (2) sharply, remains necessary.

The gap formula (3) may also be used with an arbitrary prior-dependent power test at the input through the moment direction $d$; it does not change the output observable $\mathcal L$. In particular a second application of (3) would require the actual difference $m(T\beta)-m(T\gamma)$, not the original $d$.
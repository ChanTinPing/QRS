# 3-SAT North VI. One common warning in all the replicas

Internal proof. Continue the one-cut stationary channel of [South XXVI](../planting/ONE-CHANNEL.md), using [North IV's rows](FULL-ROWS.md) and the scalar notation of [V](MIXED-SQUARE.md). This note imposes additional restrictions on the moments **before** testing any score. There is no sign conclusion over the whole interval here.

Let $c_i=EX^i$, $m_{j,t}=E P^j X^t$ for a stationary channel with $E[P\mid X]=X$, and $M=EP^2$. For two independent copies put $z=XX', Z=PP'$. Use a Poisson list of mean $\lambda$ of independent such pairs. Its posterior and prior survival products are $A=\prod(1-Z)$ and $a=\prod(1-z)$. Use $D,b$ for the opposite independent list, $W=A+D-AD$, $w=a+b-ab$. Thus the update is $(1-A)D/W$ under tilt $W/w$, with the zero-weight convention.

For $j\ge1$ define
$$
 R_{j,t}=\lambda E[(1-Z)Z^j z^t]
        =\lambda(m_{j,t}^2-m_{j+1,t}^2),\quad
 \rho_j=R_{j,0},\quad p_j=1-e^{-\rho_j},\quad
 \theta_j=\sum_{t\ge1} R_{j,t}.
$$
The prior row and its leading entry are
$$
 K_{0t}=E\frac{ab}{w}\left(\frac{a(1-b)}w\right)^t,\qquad
 H=K_{00}=1-2c_1>0 .
$$
Define $\psi(x)=(1-e^{-x})/x$ with value $1$ at zero, and put
$$
 \delta_j=e^{-\rho_j}\psi(\theta_j)\sum_{t\ge1}K_{0t} R_{j,t},
 \qquad L_j=H p_j+\delta_j .
$$
All inputs are nonnegative. Indeed $E[(1-Z)Z^j\mid z]\le z(1-z)$, so
$$
 \theta_j\le\lambda c_2^2,\qquad
 \sum_{t\ge r}R_{j,t}\le\lambda c_{r+1}^2\quad(r\ge1).
$$

**Theorem.** For any $J\ge2$, a necessary condition for stationarity is
$$
 \boxed{\quad
 c_1-M\ \ge\ L_1+\frac{p_1L_2+p_2\delta_1}{2}
                 +\frac1H\sum_{j=2}^J L_j^2 .\quad}                 \tag{1}
$$
A second, sometimes sharper version is
$$
 c_1-M\ \ge\ L_1+\sum_{j=1}^{J-1}
       (H p_jp_{j+1}+p_j\delta_{j+1}+p_{j+1}\delta_j).              \tag{2}
$$
These tests do not assume a local maximum or a regular conditional law.

## 1. Adjacent products

Define nonnegative sequences $h_{j,t}=E[A(1-A)^j(1-a)^t]$, $j,t\ge0$; write $h_j=(h_{j,t})_{t\ge0}$. Then $\|h_0\|_2^2=H$ by geometric expansion and conditioning $A$ on the priors. The variance remaining after one update is exactly
$$
 c_1-M=E\frac{AD(1-A)}{wW}=\sum_{j\ge0}\langle h_j,h_{j+1}\rangle . \tag{3}
$$
Both geometric series use nonnegative terms; at $W=0$ every numerator vanishes. For fixed $t$ write $x_j=h_{j,t}$. Then $x_j$ decreases to zero and $x_j-x_{j+1}$ is nonincreasing. In particular $\sum_{j\ge1}(x_j-x_{j+1})^2\le (x_1-x_2)x_1$, so
$$
 \sum_{j\ge1} x_j x_{j+1}\ge \tfrac12 x_1 x_2+\sum_{j\ge2} x_j^2.  \tag{4}
$$
One can take finite partial sums in the identity for the squared differences and pass to the limit. We now show
$$
 h_j\ge p_j h_0\text{ coordinatewise},\qquad
 \langle h_j-p_j h_0,h_0\rangle\ge\delta_j .                       \tag{5}
$$
Then (2) follows by multiplying the coordinatewise bounds with their nonnegative excesses and discarding only the product of excesses. For (1) also use $\|h_j\|_2^2\ge\langle h_j,h_0\rangle^2/H$ in (4).

## 2. Shared warning and its overlap price

Tilt the law of the first list by $A/EA$. It stays Poisson with intensity $\lambda(1-Z)$ times the original pair law; write $E_*$ for this expectation. Given the list, make $j$ independent copies of the hit experiment, using probability $Z$ at each mark. The event that every copy is hit contains the event that **one and the same mark** hits all $j$ copies. Mark the latter warnings blue. Their intensity is $\lambda(1-Z)Z^j$ times the pair law. This is ordinary independent thinning conditional on the list. Thus for any nonnegative nonincreasing $G$ on $(0,1]$,
$$
 E_*[(1-A)^j G(a)]\ \ge\
 p_j E_*G(a)+e^{-\rho_j}\big[E_*G(a)-E_{*,0}G(a)\big],              \tag{6}
$$
where $E_{*,u}$ retains all nonblue points and a fraction $u$ of the blue intensity. The last difference is nonnegative by inclusion of lists. Taking $G(a)=(1-a)^t$ gives the first part of (5).

For the second part take $G(a)=E_b[b/(a+b-ab)]=\sum_t h_{0,t}(1-a)^t$, bounded by one. For an added mark with prior $z$ the increment at fixed opposite arm is
$$
 \Delta_z G_b(a)=\frac{ab(1-b)z}{w\,[b+a(1-z)(1-b)]}.
$$
For $0<y\le1$, each denominator factor at $ay$ is at least $y$ times the corresponding one at $a$, whence $\Delta_z G_b(ay)\le y^{-1}\Delta_z G_b(a)$. The product $y$ from the independent omitted blue process has $E y^{-1}=\exp((1-u)\theta_j)$. Consequently
$$
 E_{*,u}\Delta_z G(a)\ \ge\
              e^{-(1-u)\theta_j}E_*\Delta_z G(a).
$$
Differentiate $E_{*,u}G(a)$ by Poisson insertion of a blue mark, then integrate over $0\le u\le1$. Differentiation is legitimate by boundedness of $G$ and finite intensity. Finally
$$
 EA\cdot E_*\Delta_z G(a)
   = E\frac{ab}w\frac{zV}{1-zV}
   =\sum_{t\ge1}K_{0t}z^t,\qquad V=\frac{a(1-b)}w,
$$
where $EA\cdot E_*$ means the normalizing constant times tilted expectation. Use conditioning on all scalar priors in the first equality. Substitution in (6), multiplied by $EA$, gives precisely the second assertion of (5).

## 3. Use as a linear price on the squared moments

A convenient relaxation for combination with [South XXVIII](../planting/MIDDLE.md) is as follows. On a prescribed interval for $M$ use
$$
 u_j\ge\min\{\rho_1,\lambda c_1^2 (1-1/j)^{j-1}/j\},\qquad
 v_j\ge\theta_j .
$$
The bound on $\rho_j$ follows by maximizing $(1-Z) Z^{j-1}$ and by monotonicity in $j$ (use $0^0=1$). Replace $p_j$ by $\psi(u_j)\rho_j$ and $\delta_j$ by $e^{-u_j}\psi(v_j)\sum_{1\le t\le T}K_{0t}R_{j,t}$. These are lower bounds. In the product term of (1), use a constant lower bound on $p_1$ and discard $p_2\delta_1$ if desired. For each square use $L_j^2/H\ge2q_j L_j-Hq_j^2$ with any prescribed $q_j\ge0$. The resulting affine necessary inequalities in $m_{s,t}^2$ can be fed to the same finite box as the two tangent tests; the $j=1$ slot of $R$ uses $m_{1,t}=c_{t+1}$. This is an interface only, not an assertion that a particular grid or score test succeeds.